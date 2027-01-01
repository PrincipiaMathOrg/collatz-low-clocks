import Mathlib
import Collatz.Community.Ledger.ShieldInterceptDefs

/-!
# Shield intercept enumeration chunks 1-2

Kernel `decide` chunks of the 725,456-tuple enumeration for the union
Shield contact vanishing part (`lean-ec6662087557`); see
`ShieldInterceptDefs` and the final `ShieldInterceptVanishing`.
-/

namespace ShieldInterceptVanishing

open ShieldSlopePairs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk1 : ∀ t ∈ tuplesOf (slopePairs.take 83), goodTuple t = false := by
  have h : (tuplesOf (slopePairs.take 83)).all (fun t => !goodTuple t) = true := by
    decide +kernel
  intro t ht
  have h2 := List.all_eq_true.mp h t ht
  simpa using h2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk2 : ∀ t ∈ tuplesOf ((slopePairs.drop 83).take 43), goodTuple t = false := by
  have h : (tuplesOf ((slopePairs.drop 83).take 43)).all (fun t => !goodTuple t) = true := by
    decide +kernel
  intro t ht
  have h2 := List.all_eq_true.mp h t ht
  simpa using h2

end ShieldInterceptVanishing
