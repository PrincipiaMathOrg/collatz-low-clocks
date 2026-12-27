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

private theorem q240 : ck header 2307 chunk240=true := by decide +kernel
private theorem q241 : ck header 2317 chunk241=true := by decide +kernel
private theorem q242 : ck header 2329 chunk242=true := by decide +kernel
private theorem q243 : ck header 2338 chunk243=true := by decide +kernel
private theorem q244 : ck header 2347 chunk244=true := by decide +kernel
private theorem q245 : ck header 2353 chunk245=true := by decide +kernel
private theorem q246 : ck header 2360 chunk246=true := by decide +kernel
private theorem q247 : ck header 2370 chunk247=true := by decide +kernel
private theorem q248 : ck header 2375 chunk248=true := by decide +kernel
private theorem q249 : ck header 2381 chunk249=true := by decide +kernel
private theorem q250 : ck header 2386 chunk250=true := by decide +kernel
private theorem q251 : ck header 2392 chunk251=true := by decide +kernel
private theorem q252 : ck header 2402 chunk252=true := by decide +kernel
private theorem q253 : ck header 2409 chunk253=true := by decide +kernel
private theorem q254 : ck header 2420 chunk254=true := by decide +kernel
private theorem q255 : ck header 2429 chunk255=true := by decide +kernel
private theorem q256 : ck header 2435 chunk256=true := by decide +kernel
private theorem q257 : ck header 2449 chunk257=true := by decide +kernel
private theorem q258 : ck header 2454 chunk258=true := by decide +kernel
private theorem q259 : ck header 2463 chunk259=true := by decide +kernel
private theorem q260 : ck header 2469 chunk260=true := by decide +kernel
private theorem q261 : ck header 2474 chunk261=true := by decide +kernel
private theorem q262 : ck header 2481 chunk262=true := by decide +kernel
private theorem q263 : ck header 2487 chunk263=true := by decide +kernel

theorem p10 : G header 2307 Row314CompFiveGraph.part10.get := (ag (a:=95) (ag (a:=53) (ag (a:=31) (ag (a:=10) (cg q240) (ag (a:=12) (cg q241) (cg q242))) (ag (a:=9) (cg q243) (ag (a:=6) (cg q244) (cg q245)))) (ag (a:=21) (ag (a:=10) (cg q246) (ag (a:=5) (cg q247) (cg q248))) (ag (a:=5) (cg q249) (ag (a:=6) (cg q250) (cg q251))))) (ag (a:=52) (ag (a:=27) (ag (a:=7) (cg q252) (ag (a:=11) (cg q253) (cg q254))) (ag (a:=6) (cg q255) (ag (a:=14) (cg q256) (cg q257)))) (ag (a:=20) (ag (a:=9) (cg q258) (ag (a:=6) (cg q259) (cg q260))) (ag (a:=7) (cg q261) (ag (a:=6) (cg q262) (cg q263))))))

end CollatzConjecture.Row314SignedTailOrigins
