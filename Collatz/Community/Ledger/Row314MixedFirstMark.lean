import Collatz.Community.Ledger.Row314NestedPhysicalSupport
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.Row314MixedFirstMark

open Row314CriticalTransfer (Active)
open Row314CriticalOriginal (old L)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Mark)
open OneFamilyChainEndToEnd (V)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Every active original Three buyer is outside the original Sparse support. -/
theorem sparse_cost {b : ℕ} (active : Active old b) : V b = (9*196609)*b := by
  have one := (Row314CriticalOriginal.two_original active).1
  have off : ¬TriplingMersenneSupport.S b := by
    intro live
    have profile := TriplingOneFamilySparseRequests.sparse_profile
      (fuel:=Nat.size) (rays:=TriplingMersenneSupport.paperRequests) live
    omega
  unfold V TriplingOneFamilySparseRequests.rank
  exact ite_eq_right off

private theorem heavy {b : ℕ} (active : Active old b) : 2*V b < L*b := by
  rw [sparse_cost active, ← Nat.mul_assoc]
  have lp : 2*(9*196609) < L :=
    (by decide : 2*(9*196609) < 2^30).trans_le
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact Nat.mul_lt_mul_of_pos_right lp active.1.1

/-- Winning the Three-price branch of the mixed minimum requires the actual
original costly mark, with its original private extra exclusions. -/
theorem actual_mark {b : ℕ} (active : Active old b) (wins : old b ≤ 2*V b) :
    b%576=82 ∧ old b=b ∧ Mark Extra b := by
  obtain ⟨one,prices⟩ := Row314CriticalOriginal.two_original active
  have tooHigh := heavy active
  have lite : old b=b := prices.resolve_right (fun eqn => by omega)
  refine ⟨one,lite,?_⟩
  by_contra off
  have held : Shield b := by
    obtain ⟨h,eqn,_,cb,_⟩ := Row314CriticalOriginal.critical active
    rw [eqn] at off one ⊢
    rcases (cb.resolve_right off).1.1 with ⟨_,held⟩ | ⟨phase,_⟩
    · exact held
    · change (82+288*h)%576=82 at one
      omega
  have full := Row314CriticalOriginal.at_shield one held off
  omega

#print axioms sparse_cost
#print axioms actual_mark
end CollatzConjecture.Row314MixedFirstMark
