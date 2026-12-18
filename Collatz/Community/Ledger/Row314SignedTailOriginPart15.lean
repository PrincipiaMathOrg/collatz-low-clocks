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

private theorem q360 : ck header 3218 chunk360=true := by decide +kernel
private theorem q361 : ck header 3225 chunk361=true := by decide +kernel
private theorem q362 : ck header 3229 chunk362=true := by decide +kernel
private theorem q363 : ck header 3234 chunk363=true := by decide +kernel
private theorem q364 : ck header 3239 chunk364=true := by decide +kernel
private theorem q365 : ck header 3242 chunk365=true := by decide +kernel
private theorem q366 : ck header 3247 chunk366=true := by decide +kernel
private theorem q367 : ck header 3251 chunk367=true := by decide +kernel
private theorem q368 : ck header 3259 chunk368=true := by decide +kernel
private theorem q369 : ck header 3264 chunk369=true := by decide +kernel
private theorem q370 : ck header 3269 chunk370=true := by decide +kernel
private theorem q371 : ck header 3275 chunk371=true := by decide +kernel
private theorem q372 : ck header 3280 chunk372=true := by decide +kernel
private theorem q373 : ck header 3286 chunk373=true := by decide +kernel
private theorem q374 : ck header 3291 chunk374=true := by decide +kernel
private theorem q375 : ck header 3295 chunk375=true := by decide +kernel
private theorem q376 : ck header 3304 chunk376=true := by decide +kernel
private theorem q377 : ck header 3314 chunk377=true := by decide +kernel
private theorem q378 : ck header 3324 chunk378=true := by decide +kernel
private theorem q379 : ck header 3336 chunk379=true := by decide +kernel
private theorem q380 : ck header 3347 chunk380=true := by decide +kernel
private theorem q381 : ck header 3357 chunk381=true := by decide +kernel
private theorem q382 : ck header 3367 chunk382=true := by decide +kernel
private theorem q383 : ck header 3373 chunk383=true := by decide +kernel

theorem p15 : G header 3218 Row314CompFiveGraph.part15.get := (ag (a:=62) (ag (a:=29) (ag (a:=16) (ag (a:=7) (cg q360) (ag (a:=4) (cg q361) (cg q362))) (ag (a:=5) (cg q363) (ag (a:=3) (cg q364) (cg q365)))) (ag (a:=17) (ag (a:=4) (cg q366) (ag (a:=8) (cg q367) (cg q368))) (ag (a:=5) (cg q369) (ag (a:=6) (cg q370) (cg q371))))) (ag (a:=44) (ag (a:=15) (ag (a:=6) (cg q372) (ag (a:=5) (cg q373) (cg q374))) (ag (a:=9) (cg q375) (ag (a:=10) (cg q376) (cg q377)))) (ag (a:=33) (ag (a:=12) (cg q378) (ag (a:=11) (cg q379) (cg q380))) (ag (a:=10) (cg q381) (ag (a:=6) (cg q382) (cg q383))))))

end CollatzConjecture.Row314SignedTailOrigins
