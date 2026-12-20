import Collatz.Ledger.PowerNarrow12Owners
import Collatz.Ledger.PowerTariffPaths

namespace CollatzConjecture.PowerNarrow12Cases.R04M020
open ThreeHeightSixGateCertificates (Form)
open PowerTariffPaths (Holds split part)
open PowerThreadProof (Tree)
open PowerGate504Fast (test fromWords)
open PowerNarrow12Owners (book)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 16384

private def line4 : Form := ⟨645745982986911826,1109305553370218496⟩

private theorem use4 {u v : ℕ} (tree : Tree)
    (ok : test (fromWords book) line4 33 u v tree=true) :
    Holds line4 u v := part book tree ok

private def t4n0 : Tree :=
  .path 24979154376911988741494384867648605988615624514468231658789047686141906866319311868561233197975690166629324095460192073666918112702235743825788950
private theorem p4n0 : Holds line4 0 1 :=
  use4 t4n0 (by decide +kernel)

theorem paid : Holds ⟨645745982986911826,1109305553370218496⟩ 0 1 :=
  p4n0

#print axioms paid
end CollatzConjecture.PowerNarrow12Cases.R04M020
