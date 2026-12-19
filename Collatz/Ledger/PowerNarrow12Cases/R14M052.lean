import Collatz.Ledger.PowerNarrow12Owners
import Collatz.Ledger.PowerTariffPaths

namespace CollatzConjecture.PowerNarrow12Cases.R14M052
open ThreeHeightSixGateCertificates (Form)
open PowerTariffPaths (Holds split part)
open PowerThreadProof (Tree)
open PowerGate504Fast (test fromWords)
open PowerNarrow12Owners (book)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 16384

private def line14 : Form := ⟨49134257742938194,369768517790072832⟩

private theorem use14 {u v : ℕ} (tree : Tree)
    (ok : test (fromWords book) line14 33 u v tree=true) :
    Holds line14 u v := part book tree ok

private def t14n0 : Tree :=
  .path 14824463834439674471212160497817854824095721260202460216407834377177179289092809
private theorem p14n0 : Holds line14 0 1 :=
  use14 t14n0 (by decide +kernel)

theorem paid : Holds ⟨49134257742938194,369768517790072832⟩ 0 1 :=
  p14n0

#print axioms paid
end CollatzConjecture.PowerNarrow12Cases.R14M052
