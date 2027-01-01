import Collatz.Ledger.PowerNarrow12Owners
import Collatz.Ledger.PowerTariffPaths

namespace CollatzConjecture.PowerNarrow12Cases.R20M058
open ThreeHeightSixGateCertificates (Form)
open PowerTariffPaths (Holds split part)
open PowerThreadProof (Tree)
open PowerGate504Fast (test fromWords)
open PowerNarrow12Owners (book)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 16384

private def line20 : Form := ⟨1784423678886936658,2218611106740436992⟩

private theorem use20 {u v : ℕ} (tree : Tree)
    (ok : test (fromWords book) line20 34 u v tree=true) :
    Holds line20 u v := part book tree ok

private def t20n0 : Tree :=
  .path 135991576071067661826919352360261693390413248312478645136587668396806884049977471103050117628787301991627525889997612189819877553546264014905811564499620944667827191382347402517899706457
private theorem p20n0 : Holds line20 0 1 :=
  use20 t20n0 (by decide +kernel)

theorem paid : Holds ⟨1784423678886936658,2218611106740436992⟩ 0 1 :=
  p20n0

#print axioms paid
end CollatzConjecture.PowerNarrow12Cases.R20M058
