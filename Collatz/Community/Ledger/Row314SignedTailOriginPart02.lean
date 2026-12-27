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

private theorem q48 : ck header 388 chunk48=true := by decide +kernel
private theorem q49 : ck header 393 chunk49=true := by decide +kernel
private theorem q50 : ck header 402 chunk50=true := by decide +kernel
private theorem q51 : ck header 420 chunk51=true := by decide +kernel
private theorem q52 : ck header 432 chunk52=true := by decide +kernel
private theorem q53 : ck header 438 chunk53=true := by decide +kernel
private theorem q54 : ck header 447 chunk54=true := by decide +kernel
private theorem q55 : ck header 464 chunk55=true := by decide +kernel
private theorem q56 : ck header 480 chunk56=true := by decide +kernel
private theorem q57 : ck header 491 chunk57=true := by decide +kernel
private theorem q58 : ck header 501 chunk58=true := by decide +kernel
private theorem q59 : ck header 516 chunk59=true := by decide +kernel
private theorem q60 : ck header 535 chunk60=true := by decide +kernel
private theorem q61 : ck header 545 chunk61=true := by decide +kernel
private theorem q62 : ck header 557 chunk62=true := by decide +kernel
private theorem q63 : ck header 574 chunk63=true := by decide +kernel
private theorem q64 : ck header 583 chunk64=true := by decide +kernel
private theorem q65 : ck header 591 chunk65=true := by decide +kernel
private theorem q66 : ck header 598 chunk66=true := by decide +kernel
private theorem q67 : ck header 606 chunk67=true := by decide +kernel
private theorem q68 : ck header 618 chunk68=true := by decide +kernel
private theorem q69 : ck header 629 chunk69=true := by decide +kernel
private theorem q70 : ck header 643 chunk70=true := by decide +kernel
private theorem q71 : ck header 658 chunk71=true := by decide +kernel

theorem p2 : G header 388 Row314CompFiveGraph.part2.get := (ag (a:=147) (ag (a:=59) (ag (a:=32) (ag (a:=5) (cg q48) (ag (a:=9) (cg q49) (cg q50))) (ag (a:=12) (cg q51) (ag (a:=6) (cg q52) (cg q53)))) (ag (a:=44) (ag (a:=17) (cg q54) (ag (a:=16) (cg q55) (cg q56))) (ag (a:=10) (cg q57) (ag (a:=15) (cg q58) (cg q59))))) (ag (a:=63) (ag (a:=39) (ag (a:=10) (cg q60) (ag (a:=12) (cg q61) (cg q62))) (ag (a:=9) (cg q63) (ag (a:=8) (cg q64) (cg q65)))) (ag (a:=31) (ag (a:=8) (cg q66) (ag (a:=12) (cg q67) (cg q68))) (ag (a:=14) (cg q69) (ag (a:=15) (cg q70) (cg q71))))))

end CollatzConjecture.Row314SignedTailOrigins
