import Collatz.Community.Ledger.OriginalHalfSegments00
import Collatz.Community.Ledger.OriginalHalfSegments05
import Collatz.Community.Ledger.OriginalHalfSegments10
import Collatz.Community.Ledger.OriginalHalfSegments15
import Collatz.Community.Ledger.OriginalHalfSegments20
namespace CollatzConjecture.OriginalHalfSegments
open OriginalHalfGateGraph (Checks join)
theorem audit : Checks Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))
#print axioms audit
end CollatzConjecture.OriginalHalfSegments
