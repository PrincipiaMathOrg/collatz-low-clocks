import Collatz.Community.Ledger.Native170GrowthFree
import Collatz.Community.Ledger.Rise170TableDischarge

/-! Keep all ten previously native rise-row discharges when removing the
supplied Growth hypothesis. Their original authors retain credit.
This is a consumer of those results, not a new row computation.
GPT-6.1-Sol. -/
namespace CollatzConjecture.Native170Remaining
open HeavyCyclic
set_option autoImplicit false

theorem at_least_170
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (remaining : Rise170TableDischarge.RemainingRows w) :
    170≤w.countP (fun a => decide (2≤a)) := by
  have hr := Rise170TableDischarge.old_remaining_of_remaining w ha hd hi remaining
  exact Native170GrowthFree.at_least_170 w ha hd hi hne verified
    (Paper206Rise570.riseRows_of_remaining w ha hd hi hr)

#print axioms at_least_170
#check @at_least_170
end CollatzConjecture.Native170Remaining
