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

private theorem q24 : ck header 189 chunk24=true := by decide +kernel
private theorem q25 : ck header 194 chunk25=true := by decide +kernel
private theorem q26 : ck header 199 chunk26=true := by decide +kernel
private theorem q27 : ck header 205 chunk27=true := by decide +kernel
private theorem q28 : ck header 211 chunk28=true := by decide +kernel
private theorem q29 : ck header 216 chunk29=true := by decide +kernel
private theorem q30 : ck header 225 chunk30=true := by decide +kernel
private theorem q31 : ck header 232 chunk31=true := by decide +kernel
private theorem q32 : ck header 240 chunk32=true := by decide +kernel
private theorem q33 : ck header 248 chunk33=true := by decide +kernel
private theorem q34 : ck header 255 chunk34=true := by decide +kernel
private theorem q35 : ck header 261 chunk35=true := by decide +kernel
private theorem q36 : ck header 266 chunk36=true := by decide +kernel
private theorem q37 : ck header 273 chunk37=true := by decide +kernel
private theorem q38 : ck header 283 chunk38=true := by decide +kernel
private theorem q39 : ck header 288 chunk39=true := by decide +kernel
private theorem q40 : ck header 295 chunk40=true := by decide +kernel
private theorem q41 : ck header 312 chunk41=true := by decide +kernel
private theorem q42 : ck header 323 chunk42=true := by decide +kernel
private theorem q43 : ck header 339 chunk43=true := by decide +kernel
private theorem q44 : ck header 353 chunk44=true := by decide +kernel
private theorem q45 : ck header 366 chunk45=true := by decide +kernel
private theorem q46 : ck header 376 chunk46=true := by decide +kernel
private theorem q47 : ck header 383 chunk47=true := by decide +kernel

theorem p1 : G header 189 Row314CompFiveGraph.part1.get := (ag (a:=77) (ag (a:=36) (ag (a:=16) (ag (a:=5) (cg q24) (ag (a:=5) (cg q25) (cg q26))) (ag (a:=6) (cg q27) (ag (a:=5) (cg q28) (cg q29)))) (ag (a:=23) (ag (a:=7) (cg q30) (ag (a:=8) (cg q31) (cg q32))) (ag (a:=7) (cg q33) (ag (a:=6) (cg q34) (cg q35))))) (ag (a:=57) (ag (a:=22) (ag (a:=7) (cg q36) (ag (a:=10) (cg q37) (cg q38))) (ag (a:=7) (cg q39) (ag (a:=17) (cg q40) (cg q41)))) (ag (a:=43) (ag (a:=16) (cg q42) (ag (a:=14) (cg q43) (cg q44))) (ag (a:=10) (cg q45) (ag (a:=7) (cg q46) (cg q47))))))

end CollatzConjecture.Row314SignedTailOrigins
