import Collatz.Ledger.PowerNarrow12Owners
import Collatz.Ledger.PowerTariffPaths

namespace CollatzConjecture.PowerNarrow12Cases.R09M037
open ThreeHeightSixGateCertificates (Form)
open PowerTariffPaths (Holds split part)
open PowerThreadProof (Tree)
open PowerGate504Fast (test fromWords)
open PowerNarrow12Owners (book)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 16384

private def line9 : Form := ⟨275977465196838994,1109305553370218496⟩

private theorem use9 {u v : ℕ} (tree : Tree)
    (ok : test (fromWords book) line9 33 u v tree=true) :
    Holds line9 u v := part book tree ok

private def t9n0 : Tree :=
  .path 439437931030823932375198028489474257473920432555036400867126439014252390014645405158175322762185634691271914126326745211541319177816616955677060564495503556630
private theorem p9n0 : Holds line9 0 1 :=
  use9 t9n0 (by decide +kernel)

theorem paid : Holds ⟨275977465196838994,1109305553370218496⟩ 0 1 :=
  p9n0

#print axioms paid
end CollatzConjecture.PowerNarrow12Cases.R09M037
