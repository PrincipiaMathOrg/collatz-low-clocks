import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverData
namespace CollatzConjecture.Tranche66R6Cover
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem templates_exact_chunk3 : ((templates.drop 151).take 39).all (fun t =>
    (List.range t.p).all (fun r =>
      validBool t.seq r == decide (r ∈ t.res))) = true := by decide
end CollatzConjecture.Tranche66R6Cover
