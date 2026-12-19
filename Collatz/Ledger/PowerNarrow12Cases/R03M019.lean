import Collatz.Ledger.PowerNarrow12Owners
import Collatz.Ledger.PowerTariffPaths

namespace CollatzConjecture.PowerNarrow12Cases.R03M019
open ThreeHeightSixGateCertificates (Form)
open PowerTariffPaths (Holds split part)
open PowerThreadProof (Tree)
open PowerGate504Fast (test fromWords)
open PowerNarrow12Owners (book)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 16384

private def line3 : Form := ⟨388697732659150930,554652776685109248⟩

private theorem use3 {u v : ℕ} (tree : Tree)
    (ok : test (fromWords book) line3 32 u v tree=true) :
    Holds line3 u v := part book tree ok

private def t3n0 : Tree :=
  .three (.path 4587129210357808938570907669793757171252080541593806619384635540839660740365411743273875079558278224674878) (.path 14828050451155163239280856996152664676032771424452257447146304952159919412478014) (.path 439360110259710673075254817472211692663618791831387218324470095982465932284162263449261182542096662176706718415191642123071398035250364809917242558103258529854)
private theorem p3n0 : Holds line3 0 1 :=
  use3 t3n0 (by decide +kernel)

theorem paid : Holds ⟨388697732659150930,554652776685109248⟩ 0 1 :=
  p3n0

#print axioms paid
end CollatzConjecture.PowerNarrow12Cases.R03M019
