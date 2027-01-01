import Collatz.Community.Ledger.Row314Shared33WordGrant
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Shared33LastInterior
open Row314Shared33Dispatch
open Row314RunOneSourceOriginal (stock)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem wallet0 (k : ℕ) : stock (736061268064506816596830663494207538 + 2990762990516060714033565885630775296 * k) = (736061268064506816596830663494207538 + 2990762990516060714033565885630775296 * k) := by
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (736061268064506816596830663494207538 + 2990762990516060714033565885630775296 * k) % 301989888 = 463603762 % 301989888
  omega


/-- The last-stage archive records this literal original Interior coupon. -/
theorem original_grant : Grant true 286045952 1162261467 .direct .direct := by
  apply Row314Shared33WordGrant.grant true true 286045952 1162261467 736061268064506816596830663494207538 2990762990516060714033565885630775296 118
  · intro k
    refine ⟨by omega,by omega,?_⟩
    rw [wallet0]
    change 736061268064506816596830663494207538+2990762990516060714033565885630775296*k < 2^65*(1663047180191876914+2077601987473440768*(286045952+1162261467*k))
    omega
  · decide +kernel
  · decide +kernel

#print axioms original_grant
end CollatzConjecture.Row314Shared33LastInterior
