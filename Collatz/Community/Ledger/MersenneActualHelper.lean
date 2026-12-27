import Collatz.Community.Ledger.MersenneAdjacentPrice
import Collatz.Community.Ledger.MersenneAdjacentCells
namespace CollatzConjecture.MersenneActualHelper
open MixedNamedEvenHelper TriplingNineStackedThree EvenCoverActualParent

theorem purchase {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (hit : s%512∈MersenneAdjacentCells.book) (below : TriplingAgreementBelowWith W P (B (9*s))) :
    P (c (9*s)) ↔ P (9*c (9*s)-1) :=
  (MersenneAdjacentPrice.source inv s below).mpr (MersenneAdjacentCells.closes inv s hit)

theorem progression {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*(16+32*t)))) :
    P (c (9*(16+32*t))) ↔ P (9*c (9*(16+32*t))-1) := by
  apply purchase inv _ _ below
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  apply List.any_eq_true.mpr
  refine ⟨⟨16,32,23,8⟩,by simp [MersenneAdjacentCells.cells],?_⟩
  change decide (((16+32*t)%512)%32=16)=true
  exact decide_eq_true (by omega)
#print axioms purchase
#print axioms progression
end CollatzConjecture.MersenneActualHelper
