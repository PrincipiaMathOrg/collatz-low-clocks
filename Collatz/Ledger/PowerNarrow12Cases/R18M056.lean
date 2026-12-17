import Collatz.Ledger.PowerNarrow12Owners
import Collatz.Ledger.PowerTariffPaths

namespace CollatzConjecture.PowerNarrow12Cases.R18M056
open ThreeHeightSixGateCertificates (Form)
open PowerTariffPaths (Holds split part)
open PowerThreadProof (Tree)
open PowerGate504Fast (test fromWords)
open PowerNarrow12Owners (book)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 16384

private def line18 : Form := ⟨429783123524714578,554652776685109248⟩

private theorem use18 {u v : ℕ} (tree : Tree)
    (ok : test (fromWords book) line18 32 u v tree=true) :
    Holds line18 u v := part book tree ok

private def t18n0 : Tree :=
  .path 47897572026222372340302873231736578644614537289007166
private theorem p18n0 : Holds line18 0 1 :=
  use18 t18n0 (by decide +kernel)

theorem paid : Holds ⟨429783123524714578,554652776685109248⟩ 0 1 :=
  p18n0

#print axioms paid
end CollatzConjecture.PowerNarrow12Cases.R18M056
