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

private theorem q600 : ck header 4748 chunk600=true := by decide +kernel
private theorem q601 : ck header 4755 chunk601=true := by decide +kernel
private theorem q602 : ck header 4761 chunk602=true := by decide +kernel
private theorem q603 : ck header 4764 chunk603=true := by decide +kernel
private theorem q604 : ck header 4768 chunk604=true := by decide +kernel
private theorem q605 : ck header 4773 chunk605=true := by decide +kernel
private theorem q606 : ck header 4777 chunk606=true := by decide +kernel
private theorem q607 : ck header 4781 chunk607=true := by decide +kernel
private theorem q608 : ck header 4788 chunk608=true := by decide +kernel
private theorem q609 : ck header 4794 chunk609=true := by decide +kernel
private theorem q610 : ck header 4804 chunk610=true := by decide +kernel
private theorem q611 : ck header 4811 chunk611=true := by decide +kernel
private theorem q612 : ck header 4816 chunk612=true := by decide +kernel
private theorem q613 : ck header 4821 chunk613=true := by decide +kernel
private theorem q614 : ck header 4826 chunk614=true := by decide +kernel
private theorem q615 : ck header 4832 chunk615=true := by decide +kernel
private theorem q616 : ck header 4838 chunk616=true := by decide +kernel
private theorem q617 : ck header 4843 chunk617=true := by decide +kernel
private theorem q618 : ck header 4848 chunk618=true := by decide +kernel
private theorem q619 : ck header 4854 chunk619=true := by decide +kernel
private theorem q620 : ck header 4860 chunk620=true := by decide +kernel

theorem p25 : G header 4748 Row314CompFiveGraph.part25.get := (ag (a:=56) (ag (a:=25) (ag (a:=13) (ag (a:=7) (cg q600) (cg q601)) (ag (a:=3) (cg q602) (ag (a:=4) (cg q603) (cg q604)))) (ag (a:=8) (ag (a:=4) (cg q605) (cg q606)) (ag (a:=7) (cg q607) (ag (a:=6) (cg q608) (cg q609))))) (ag (a:=28) (ag (a:=12) (ag (a:=7) (cg q610) (cg q611)) (ag (a:=5) (cg q612) (ag (a:=5) (cg q613) (cg q614)))) (ag (a:=16) (ag (a:=6) (cg q615) (ag (a:=5) (cg q616) (cg q617))) (ag (a:=6) (cg q618) (ag (a:=6) (cg q619) (cg q620))))))

end CollatzConjecture.Row314SignedTailOrigins
