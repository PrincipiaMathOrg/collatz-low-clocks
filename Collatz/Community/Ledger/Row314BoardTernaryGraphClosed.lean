import Collatz.Community.Ledger.Row314BoardTernaryBlock0
import Collatz.Community.Ledger.Row314BoardTernaryBlock1
import Collatz.Community.Ledger.Row314BoardTernaryBlock2
import Collatz.Community.Ledger.Row314BoardTernaryBlock3
import Collatz.Community.Ledger.Row314BoardTernaryBlock4
import Collatz.Community.Ledger.Row314BoardTernaryBlock5
import Collatz.Community.Ledger.Row314BoardTernaryBlock6

namespace CollatzConjecture.Row314BoardTernaryGraphClosed
open Row314BoardTernaryPrimitives

theorem complete : Good 0 4865 := (join (join Row314BoardTernaryBlock0.complete (join Row314BoardTernaryBlock1.complete Row314BoardTernaryBlock2.complete)) (join (join Row314BoardTernaryBlock3.complete Row314BoardTernaryBlock4.complete) (join Row314BoardTernaryBlock5.complete Row314BoardTernaryBlock6.complete)))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 5000000 in
/-- Beyond its 4,865 original nodes the literal graph has no lookup. -/
theorem after_end (j : ℕ) : Row314CompFiveGraph.book.get (j+4865)=none := by rfl

private theorem found_bounded {i : ℕ} {n : Row314EnvelopeFootprintBatch.Node}
    (found : Row314CompFiveGraph.book.get i = some n) : i < 4865 := by
  by_contra bad
  have eq : i-4865+4865 = i := by omega
  have h := after_end (i-4865)
  rw [eq,found] at h
  contradiction

theorem no_endpoint {i v c : ℕ} (path : Row314CompFiveGraph.Used i v c)
    {f : ThreeHeightSixGateCertificates.Form} (mem : f ∈ buyers) (j : ℕ) :
    c ≠ ThreeHeightSixGateCertificates.value f j := by
  apply no_used complete path mem j
  cases path with
  | primitive found _ _ => exact found_bounded found
  | via found _ _ _ _ _ _ => exact found_bounded found

#print axioms complete
#print axioms no_endpoint
end CollatzConjecture.Row314BoardTernaryGraphClosed
