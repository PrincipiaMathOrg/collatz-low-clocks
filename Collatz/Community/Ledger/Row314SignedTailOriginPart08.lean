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

private theorem q192 : ck header 2017 chunk192=true := by decide +kernel
private theorem q193 : ck header 2021 chunk193=true := by decide +kernel
private theorem q194 : ck header 2028 chunk194=true := by decide +kernel
private theorem q195 : ck header 2044 chunk195=true := by decide +kernel
private theorem q196 : ck header 2052 chunk196=true := by decide +kernel
private theorem q197 : ck header 2057 chunk197=true := by decide +kernel
private theorem q198 : ck header 2064 chunk198=true := by decide +kernel
private theorem q199 : ck header 2071 chunk199=true := by decide +kernel
private theorem q200 : ck header 2078 chunk200=true := by decide +kernel
private theorem q201 : ck header 2087 chunk201=true := by decide +kernel
private theorem q202 : ck header 2097 chunk202=true := by decide +kernel
private theorem q203 : ck header 2102 chunk203=true := by decide +kernel
private theorem q204 : ck header 2107 chunk204=true := by decide +kernel
private theorem q205 : ck header 2111 chunk205=true := by decide +kernel
private theorem q206 : ck header 2116 chunk206=true := by decide +kernel
private theorem q207 : ck header 2121 chunk207=true := by decide +kernel
private theorem q208 : ck header 2126 chunk208=true := by decide +kernel
private theorem q209 : ck header 2132 chunk209=true := by decide +kernel
private theorem q210 : ck header 2137 chunk210=true := by decide +kernel
private theorem q211 : ck header 2142 chunk211=true := by decide +kernel
private theorem q212 : ck header 2146 chunk212=true := by decide +kernel
private theorem q213 : ck header 2150 chunk213=true := by decide +kernel
private theorem q214 : ck header 2155 chunk214=true := by decide +kernel
private theorem q215 : ck header 2160 chunk215=true := by decide +kernel

theorem p8 : G header 2017 Row314CompFiveGraph.part8.get := (ag (a:=90) (ag (a:=47) (ag (a:=27) (ag (a:=4) (cg q192) (ag (a:=7) (cg q193) (cg q194))) (ag (a:=8) (cg q195) (ag (a:=5) (cg q196) (cg q197)))) (ag (a:=23) (ag (a:=7) (cg q198) (ag (a:=7) (cg q199) (cg q200))) (ag (a:=10) (cg q201) (ag (a:=5) (cg q202) (cg q203))))) (ag (a:=30) (ag (a:=14) (ag (a:=4) (cg q204) (ag (a:=5) (cg q205) (cg q206))) (ag (a:=5) (cg q207) (ag (a:=6) (cg q208) (cg q209)))) (ag (a:=13) (ag (a:=5) (cg q210) (ag (a:=4) (cg q211) (cg q212))) (ag (a:=5) (cg q213) (ag (a:=5) (cg q214) (cg q215))))))

end CollatzConjecture.Row314SignedTailOrigins
