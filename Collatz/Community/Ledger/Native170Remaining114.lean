import Collatz.Community.Ledger.Native170Remaining
import Collatz.Community.Ledger.Rise170ThreeRise76

/-! Combine the growth-free170 consumer with the three-rise76 row and
the ten previous discharges. Original authors retain all source credit.
This removes neither F71 nor the114 residual rows. GPT-6.1-Sol. -/
namespace CollatzConjecture.Native170Remaining114
open HeavyCyclic
set_option autoImplicit false

theorem at_least_170
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (remaining : Rise170ThreeRise76.RemainingRows w) :
    170≤w.countP (fun a => decide (2≤a)) :=
  Native170Remaining.at_least_170 verified w ha hd hi hne
    (Rise170ThreeRise76.old_remaining_of_remaining w ha hd hi remaining)

#print axioms at_least_170
#check @at_least_170
end CollatzConjecture.Native170Remaining114
