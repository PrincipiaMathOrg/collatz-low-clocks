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

private theorem q168 : ck header 1776 chunk168=true := by decide +kernel
private theorem q169 : ck header 1783 chunk169=true := by decide +kernel
private theorem q170 : ck header 1790 chunk170=true := by decide +kernel
private theorem q171 : ck header 1798 chunk171=true := by decide +kernel
private theorem q172 : ck header 1805 chunk172=true := by decide +kernel
private theorem q173 : ck header 1812 chunk173=true := by decide +kernel
private theorem q174 : ck header 1820 chunk174=true := by decide +kernel
private theorem q175 : ck header 1826 chunk175=true := by decide +kernel
private theorem q176 : ck header 1833 chunk176=true := by decide +kernel
private theorem q177 : ck header 1839 chunk177=true := by decide +kernel
private theorem q178 : ck header 1848 chunk178=true := by decide +kernel
private theorem q179 : ck header 1856 chunk179=true := by decide +kernel
private theorem q180 : ck header 1874 chunk180=true := by decide +kernel
private theorem q181 : ck header 1892 chunk181=true := by decide +kernel
private theorem q182 : ck header 1909 chunk182=true := by decide +kernel
private theorem q183 : ck header 1929 chunk183=true := by decide +kernel
private theorem q184 : ck header 1940 chunk184=true := by decide +kernel
private theorem q185 : ck header 1957 chunk185=true := by decide +kernel
private theorem q186 : ck header 1970 chunk186=true := by decide +kernel
private theorem q187 : ck header 1984 chunk187=true := by decide +kernel
private theorem q188 : ck header 1990 chunk188=true := by decide +kernel
private theorem q189 : ck header 1994 chunk189=true := by decide +kernel
private theorem q190 : ck header 2007 chunk190=true := by decide +kernel
private theorem q191 : ck header 2013 chunk191=true := by decide +kernel

theorem p7 : G header 1776 Row314CompFiveGraph.part7.get := (ag (a:=98) (ag (a:=44) (ag (a:=22) (ag (a:=7) (cg q168) (ag (a:=7) (cg q169) (cg q170))) (ag (a:=7) (cg q171) (ag (a:=7) (cg q172) (cg q173)))) (ag (a:=19) (ag (a:=6) (cg q174) (ag (a:=7) (cg q175) (cg q176))) (ag (a:=9) (cg q177) (ag (a:=8) (cg q178) (cg q179))))) (ag (a:=96) (ag (a:=55) (ag (a:=18) (cg q180) (ag (a:=17) (cg q181) (cg q182))) (ag (a:=11) (cg q183) (ag (a:=17) (cg q184) (cg q185)))) (ag (a:=24) (ag (a:=14) (cg q186) (ag (a:=6) (cg q187) (cg q188))) (ag (a:=13) (cg q189) (ag (a:=6) (cg q190) (cg q191))))))

end CollatzConjecture.Row314SignedTailOrigins
