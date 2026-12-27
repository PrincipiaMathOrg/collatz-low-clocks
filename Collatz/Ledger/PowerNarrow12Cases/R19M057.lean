import Collatz.Ledger.PowerNarrow12Owners
import Collatz.Ledger.PowerTariffPaths

namespace CollatzConjecture.PowerNarrow12Cases.R19M057
open ThreeHeightSixGateCertificates (Form)
open PowerTariffPaths (Holds split part)
open PowerThreadProof (Tree)
open PowerGate504Fast (test fromWords)
open PowerNarrow12Owners (book)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 16384

private def line19 : Form := ⟨686831373852475474,1109305553370218496⟩

private theorem use19 {u v : ℕ} (tree : Tree)
    (ok : test (fromWords book) line19 33 u v tree=true) :
    Holds line19 u v := part book tree ok

private def t19n0 : Tree :=
  .three (.path 1419904268677123490174140864857184445428597376534815264521626530232733973058856462433994826934069020232606216497140088788813218136087) (.path 4587958135667975762688747693675903925503425415157188482070724809280922205782107344666494963352502885761047) (.path 80712213086663012414541121009800943137895352295732622253673669674340884117806669242710931918095142644776263438566768652)
private theorem p19n0 : Holds line19 0 1 :=
  use19 t19n0 (by decide +kernel)

theorem paid : Holds ⟨686831373852475474,1109305553370218496⟩ 0 1 :=
  p19n0

#print axioms paid
end CollatzConjecture.PowerNarrow12Cases.R19M057
