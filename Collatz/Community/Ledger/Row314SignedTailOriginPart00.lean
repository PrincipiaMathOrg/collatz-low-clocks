import Collatz.Community.Ledger.Row314SignedTailOriginRules

namespace CollatzConjecture.Row314SignedTailOrigins
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

open Row314CompFiveData

private theorem q0 : ck header 0 chunk0=true := by decide +kernel
private theorem q1 : ck header 20 chunk1=true := by decide +kernel
private theorem q2 : ck header 38 chunk2=true := by decide +kernel
private theorem q3 : ck header 52 chunk3=true := by decide +kernel
private theorem q4 : ck header 63 chunk4=true := by decide +kernel
private theorem q5 : ck header 78 chunk5=true := by decide +kernel
private theorem q6 : ck header 90 chunk6=true := by decide +kernel
private theorem q7 : ck header 94 chunk7=true := by decide +kernel
private theorem q8 : ck header 99 chunk8=true := by decide +kernel
private theorem q9 : ck header 104 chunk9=true := by decide +kernel
private theorem q10 : ck header 108 chunk10=true := by decide +kernel
private theorem q11 : ck header 113 chunk11=true := by decide +kernel
private theorem q12 : ck header 119 chunk12=true := by decide +kernel
private theorem q13 : ck header 125 chunk13=true := by decide +kernel
private theorem q14 : ck header 131 chunk14=true := by decide +kernel
private theorem q15 : ck header 137 chunk15=true := by decide +kernel
private theorem q16 : ck header 142 chunk16=true := by decide +kernel
private theorem q17 : ck header 147 chunk17=true := by decide +kernel
private theorem q18 : ck header 153 chunk18=true := by decide +kernel
private theorem q19 : ck header 158 chunk19=true := by decide +kernel
private theorem q20 : ck header 163 chunk20=true := by decide +kernel
private theorem q21 : ck header 169 chunk21=true := by decide +kernel
private theorem q22 : ck header 175 chunk22=true := by decide +kernel
private theorem q23 : ck header 183 chunk23=true := by decide +kernel

theorem p0 : G header 0 Row314CompFiveGraph.part0.get := (ag (a:=119) (ag (a:=90) (ag (a:=52) (ag (a:=20) (cg q0) (ag (a:=18) (cg q1) (cg q2))) (ag (a:=11) (cg q3) (ag (a:=15) (cg q4) (cg q5)))) (ag (a:=14) (ag (a:=4) (cg q6) (ag (a:=5) (cg q7) (cg q8))) (ag (a:=4) (cg q9) (ag (a:=5) (cg q10) (cg q11))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg q12) (ag (a:=6) (cg q13) (cg q14))) (ag (a:=5) (cg q15) (ag (a:=5) (cg q16) (cg q17)))) (ag (a:=16) (ag (a:=5) (cg q18) (ag (a:=5) (cg q19) (cg q20))) (ag (a:=6) (cg q21) (ag (a:=8) (cg q22) (cg q23))))))

end CollatzConjecture.Row314SignedTailOrigins
