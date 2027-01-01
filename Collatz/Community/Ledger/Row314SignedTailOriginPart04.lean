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

private theorem q96 : ck header 906 chunk96=true := by decide +kernel
private theorem q97 : ck header 911 chunk97=true := by decide +kernel
private theorem q98 : ck header 917 chunk98=true := by decide +kernel
private theorem q99 : ck header 930 chunk99=true := by decide +kernel
private theorem q100 : ck header 941 chunk100=true := by decide +kernel
private theorem q101 : ck header 954 chunk101=true := by decide +kernel
private theorem q102 : ck header 964 chunk102=true := by decide +kernel
private theorem q103 : ck header 983 chunk103=true := by decide +kernel
private theorem q104 : ck header 999 chunk104=true := by decide +kernel
private theorem q105 : ck header 1018 chunk105=true := by decide +kernel
private theorem q106 : ck header 1031 chunk106=true := by decide +kernel
private theorem q107 : ck header 1038 chunk107=true := by decide +kernel
private theorem q108 : ck header 1048 chunk108=true := by decide +kernel
private theorem q109 : ck header 1061 chunk109=true := by decide +kernel
private theorem q110 : ck header 1068 chunk110=true := by decide +kernel
private theorem q111 : ck header 1080 chunk111=true := by decide +kernel
private theorem q112 : ck header 1090 chunk112=true := by decide +kernel
private theorem q113 : ck header 1105 chunk113=true := by decide +kernel
private theorem q114 : ck header 1114 chunk114=true := by decide +kernel
private theorem q115 : ck header 1126 chunk115=true := by decide +kernel
private theorem q116 : ck header 1137 chunk116=true := by decide +kernel
private theorem q117 : ck header 1145 chunk117=true := by decide +kernel
private theorem q118 : ck header 1155 chunk118=true := by decide +kernel
private theorem q119 : ck header 1161 chunk119=true := by decide +kernel

theorem p4 : G header 906 Row314CompFiveGraph.part4.get := (ag (a:=142) (ag (a:=58) (ag (a:=24) (ag (a:=5) (cg q96) (ag (a:=6) (cg q97) (cg q98))) (ag (a:=11) (cg q99) (ag (a:=13) (cg q100) (cg q101)))) (ag (a:=54) (ag (a:=19) (cg q102) (ag (a:=16) (cg q103) (cg q104))) (ag (a:=13) (cg q105) (ag (a:=7) (cg q106) (cg q107))))) (ag (a:=66) (ag (a:=32) (ag (a:=13) (cg q108) (ag (a:=7) (cg q109) (cg q110))) (ag (a:=10) (cg q111) (ag (a:=15) (cg q112) (cg q113)))) (ag (a:=31) (ag (a:=12) (cg q114) (ag (a:=11) (cg q115) (cg q116))) (ag (a:=10) (cg q117) (ag (a:=6) (cg q118) (cg q119))))))

end CollatzConjecture.Row314SignedTailOrigins
