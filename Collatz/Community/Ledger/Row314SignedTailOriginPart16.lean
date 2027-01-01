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

private theorem q384 : ck header 3380 chunk384=true := by decide +kernel
private theorem q385 : ck header 3388 chunk385=true := by decide +kernel
private theorem q386 : ck header 3395 chunk386=true := by decide +kernel
private theorem q387 : ck header 3400 chunk387=true := by decide +kernel
private theorem q388 : ck header 3405 chunk388=true := by decide +kernel
private theorem q389 : ck header 3410 chunk389=true := by decide +kernel
private theorem q390 : ck header 3414 chunk390=true := by decide +kernel
private theorem q391 : ck header 3419 chunk391=true := by decide +kernel
private theorem q392 : ck header 3425 chunk392=true := by decide +kernel
private theorem q393 : ck header 3430 chunk393=true := by decide +kernel
private theorem q394 : ck header 3436 chunk394=true := by decide +kernel
private theorem q395 : ck header 3440 chunk395=true := by decide +kernel
private theorem q396 : ck header 3444 chunk396=true := by decide +kernel
private theorem q397 : ck header 3448 chunk397=true := by decide +kernel
private theorem q398 : ck header 3452 chunk398=true := by decide +kernel
private theorem q399 : ck header 3456 chunk399=true := by decide +kernel
private theorem q400 : ck header 3461 chunk400=true := by decide +kernel
private theorem q401 : ck header 3466 chunk401=true := by decide +kernel
private theorem q402 : ck header 3471 chunk402=true := by decide +kernel
private theorem q403 : ck header 3477 chunk403=true := by decide +kernel
private theorem q404 : ck header 3483 chunk404=true := by decide +kernel
private theorem q405 : ck header 3488 chunk405=true := by decide +kernel
private theorem q406 : ck header 3493 chunk406=true := by decide +kernel
private theorem q407 : ck header 3497 chunk407=true := by decide +kernel

theorem p16 : G header 3380 Row314CompFiveGraph.part16.get := (ag (a:=64) (ag (a:=34) (ag (a:=20) (ag (a:=8) (cg q384) (ag (a:=7) (cg q385) (cg q386))) (ag (a:=5) (cg q387) (ag (a:=5) (cg q388) (cg q389)))) (ag (a:=16) (ag (a:=5) (cg q390) (ag (a:=6) (cg q391) (cg q392))) (ag (a:=6) (cg q393) (ag (a:=4) (cg q394) (cg q395))))) (ag (a:=27) (ag (a:=12) (ag (a:=4) (cg q396) (ag (a:=4) (cg q397) (cg q398))) (ag (a:=5) (cg q399) (ag (a:=5) (cg q400) (cg q401)))) (ag (a:=17) (ag (a:=6) (cg q402) (ag (a:=6) (cg q403) (cg q404))) (ag (a:=5) (cg q405) (ag (a:=4) (cg q406) (cg q407))))))

end CollatzConjecture.Row314SignedTailOrigins
