import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CostedPointed

namespace CollatzConjecture.Row314RunFiveNoTerminal

open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge)
open Row314GraphModularAvoid (disjoint disjoint_sound In)
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

private def target : ℕ × ℕ := (69597586,95551488)
private def edge (e : Edge) : Bool :=
  e.prior.isSome || disjoint e.gate.form.constant e.gate.form.slope target
private def clean (n : Node) : Bool := n.edges.all edge
private def Clear (get : ℕ → Option Node) : Prop := ∀ k n, get k=some n → clean n=true

private theorem cg {nodes : List Node} (ok : nodes.all clean=true) :
    Clear (fun k => nodes[k]?) := by
  intro k n found
  exact List.all_eq_true.mp ok n (List.mem_of_getElem? found)

private theorem ag {a : ℕ} {f g : ℕ → Option Node} (left : Clear f) (right : Clear g) :
    Clear (fun k => if k<a then f k else g (k-a)) := by
  intro k n found
  by_cases h : k<a
  · exact left k n (by simpa [h] using found)
  · exact right (k-a) n (by simpa [h] using found)

open Row314CompFiveData

private theorem q0 : chunk0.all clean=true := by decide +kernel
private theorem q1 : chunk1.all clean=true := by decide +kernel
private theorem q2 : chunk2.all clean=true := by decide +kernel
private theorem q3 : chunk3.all clean=true := by decide +kernel
private theorem q4 : chunk4.all clean=true := by decide +kernel
private theorem q5 : chunk5.all clean=true := by decide +kernel
private theorem q6 : chunk6.all clean=true := by decide +kernel
private theorem q7 : chunk7.all clean=true := by decide +kernel
private theorem q8 : chunk8.all clean=true := by decide +kernel
private theorem q9 : chunk9.all clean=true := by decide +kernel
private theorem q10 : chunk10.all clean=true := by decide +kernel
private theorem q11 : chunk11.all clean=true := by decide +kernel
private theorem q12 : chunk12.all clean=true := by decide +kernel
private theorem q13 : chunk13.all clean=true := by decide +kernel
private theorem q14 : chunk14.all clean=true := by decide +kernel
private theorem q15 : chunk15.all clean=true := by decide +kernel
private theorem q16 : chunk16.all clean=true := by decide +kernel
private theorem q17 : chunk17.all clean=true := by decide +kernel
private theorem q18 : chunk18.all clean=true := by decide +kernel
private theorem q19 : chunk19.all clean=true := by decide +kernel
private theorem q20 : chunk20.all clean=true := by decide +kernel
private theorem q21 : chunk21.all clean=true := by decide +kernel
private theorem q22 : chunk22.all clean=true := by decide +kernel
private theorem q23 : chunk23.all clean=true := by decide +kernel
private theorem q24 : chunk24.all clean=true := by decide +kernel
private theorem q25 : chunk25.all clean=true := by decide +kernel
private theorem q26 : chunk26.all clean=true := by decide +kernel
private theorem q27 : chunk27.all clean=true := by decide +kernel
private theorem q28 : chunk28.all clean=true := by decide +kernel
private theorem q29 : chunk29.all clean=true := by decide +kernel
private theorem q30 : chunk30.all clean=true := by decide +kernel
private theorem q31 : chunk31.all clean=true := by decide +kernel
private theorem q32 : chunk32.all clean=true := by decide +kernel
private theorem q33 : chunk33.all clean=true := by decide +kernel
private theorem q34 : chunk34.all clean=true := by decide +kernel
private theorem q35 : chunk35.all clean=true := by decide +kernel
private theorem q36 : chunk36.all clean=true := by decide +kernel
private theorem q37 : chunk37.all clean=true := by decide +kernel
private theorem q38 : chunk38.all clean=true := by decide +kernel
private theorem q39 : chunk39.all clean=true := by decide +kernel
private theorem q40 : chunk40.all clean=true := by decide +kernel
private theorem q41 : chunk41.all clean=true := by decide +kernel
private theorem q42 : chunk42.all clean=true := by decide +kernel
private theorem q43 : chunk43.all clean=true := by decide +kernel
private theorem q44 : chunk44.all clean=true := by decide +kernel
private theorem q45 : chunk45.all clean=true := by decide +kernel
private theorem q46 : chunk46.all clean=true := by decide +kernel
private theorem q47 : chunk47.all clean=true := by decide +kernel
private theorem q48 : chunk48.all clean=true := by decide +kernel
private theorem q49 : chunk49.all clean=true := by decide +kernel
private theorem q50 : chunk50.all clean=true := by decide +kernel
private theorem q51 : chunk51.all clean=true := by decide +kernel
private theorem q52 : chunk52.all clean=true := by decide +kernel
private theorem q53 : chunk53.all clean=true := by decide +kernel
private theorem q54 : chunk54.all clean=true := by decide +kernel
private theorem q55 : chunk55.all clean=true := by decide +kernel
private theorem q56 : chunk56.all clean=true := by decide +kernel
private theorem q57 : chunk57.all clean=true := by decide +kernel
private theorem q58 : chunk58.all clean=true := by decide +kernel
private theorem q59 : chunk59.all clean=true := by decide +kernel
private theorem q60 : chunk60.all clean=true := by decide +kernel
private theorem q61 : chunk61.all clean=true := by decide +kernel
private theorem q62 : chunk62.all clean=true := by decide +kernel
private theorem q63 : chunk63.all clean=true := by decide +kernel
private theorem q64 : chunk64.all clean=true := by decide +kernel
private theorem q65 : chunk65.all clean=true := by decide +kernel
private theorem q66 : chunk66.all clean=true := by decide +kernel
private theorem q67 : chunk67.all clean=true := by decide +kernel
private theorem q68 : chunk68.all clean=true := by decide +kernel
private theorem q69 : chunk69.all clean=true := by decide +kernel
private theorem q70 : chunk70.all clean=true := by decide +kernel
private theorem q71 : chunk71.all clean=true := by decide +kernel
private theorem q72 : chunk72.all clean=true := by decide +kernel
private theorem q73 : chunk73.all clean=true := by decide +kernel
private theorem q74 : chunk74.all clean=true := by decide +kernel
private theorem q75 : chunk75.all clean=true := by decide +kernel
private theorem q76 : chunk76.all clean=true := by decide +kernel
private theorem q77 : chunk77.all clean=true := by decide +kernel
private theorem q78 : chunk78.all clean=true := by decide +kernel
private theorem q79 : chunk79.all clean=true := by decide +kernel
private theorem q80 : chunk80.all clean=true := by decide +kernel
private theorem q81 : chunk81.all clean=true := by decide +kernel
private theorem q82 : chunk82.all clean=true := by decide +kernel
private theorem q83 : chunk83.all clean=true := by decide +kernel
private theorem q84 : chunk84.all clean=true := by decide +kernel
private theorem q85 : chunk85.all clean=true := by decide +kernel
private theorem q86 : chunk86.all clean=true := by decide +kernel
private theorem q87 : chunk87.all clean=true := by decide +kernel
private theorem q88 : chunk88.all clean=true := by decide +kernel
private theorem q89 : chunk89.all clean=true := by decide +kernel
private theorem q90 : chunk90.all clean=true := by decide +kernel
private theorem q91 : chunk91.all clean=true := by decide +kernel
private theorem q92 : chunk92.all clean=true := by decide +kernel
private theorem q93 : chunk93.all clean=true := by decide +kernel
private theorem q94 : chunk94.all clean=true := by decide +kernel
private theorem q95 : chunk95.all clean=true := by decide +kernel
private theorem q96 : chunk96.all clean=true := by decide +kernel
private theorem q97 : chunk97.all clean=true := by decide +kernel
private theorem q98 : chunk98.all clean=true := by decide +kernel
private theorem q99 : chunk99.all clean=true := by decide +kernel
private theorem q100 : chunk100.all clean=true := by decide +kernel
private theorem q101 : chunk101.all clean=true := by decide +kernel
private theorem q102 : chunk102.all clean=true := by decide +kernel
private theorem q103 : chunk103.all clean=true := by decide +kernel
private theorem q104 : chunk104.all clean=true := by decide +kernel
private theorem q105 : chunk105.all clean=true := by decide +kernel
private theorem q106 : chunk106.all clean=true := by decide +kernel
private theorem q107 : chunk107.all clean=true := by decide +kernel
private theorem q108 : chunk108.all clean=true := by decide +kernel
private theorem q109 : chunk109.all clean=true := by decide +kernel
private theorem q110 : chunk110.all clean=true := by decide +kernel
private theorem q111 : chunk111.all clean=true := by decide +kernel
private theorem q112 : chunk112.all clean=true := by decide +kernel
private theorem q113 : chunk113.all clean=true := by decide +kernel
private theorem q114 : chunk114.all clean=true := by decide +kernel
private theorem q115 : chunk115.all clean=true := by decide +kernel
private theorem q116 : chunk116.all clean=true := by decide +kernel
private theorem q117 : chunk117.all clean=true := by decide +kernel
private theorem q118 : chunk118.all clean=true := by decide +kernel
private theorem q119 : chunk119.all clean=true := by decide +kernel
private theorem q120 : chunk120.all clean=true := by decide +kernel
private theorem q121 : chunk121.all clean=true := by decide +kernel
private theorem q122 : chunk122.all clean=true := by decide +kernel
private theorem q123 : chunk123.all clean=true := by decide +kernel
private theorem q124 : chunk124.all clean=true := by decide +kernel
private theorem q125 : chunk125.all clean=true := by decide +kernel
private theorem q126 : chunk126.all clean=true := by decide +kernel
private theorem q127 : chunk127.all clean=true := by decide +kernel
private theorem q128 : chunk128.all clean=true := by decide +kernel
private theorem q129 : chunk129.all clean=true := by decide +kernel
private theorem q130 : chunk130.all clean=true := by decide +kernel
private theorem q131 : chunk131.all clean=true := by decide +kernel
private theorem q132 : chunk132.all clean=true := by decide +kernel
private theorem q133 : chunk133.all clean=true := by decide +kernel
private theorem q134 : chunk134.all clean=true := by decide +kernel
private theorem q135 : chunk135.all clean=true := by decide +kernel
private theorem q136 : chunk136.all clean=true := by decide +kernel
private theorem q137 : chunk137.all clean=true := by decide +kernel
private theorem q138 : chunk138.all clean=true := by decide +kernel
private theorem q139 : chunk139.all clean=true := by decide +kernel
private theorem q140 : chunk140.all clean=true := by decide +kernel
private theorem q141 : chunk141.all clean=true := by decide +kernel
private theorem q142 : chunk142.all clean=true := by decide +kernel
private theorem q143 : chunk143.all clean=true := by decide +kernel
private theorem q144 : chunk144.all clean=true := by decide +kernel
private theorem q145 : chunk145.all clean=true := by decide +kernel
private theorem q146 : chunk146.all clean=true := by decide +kernel
private theorem q147 : chunk147.all clean=true := by decide +kernel
private theorem q148 : chunk148.all clean=true := by decide +kernel
private theorem q149 : chunk149.all clean=true := by decide +kernel
private theorem q150 : chunk150.all clean=true := by decide +kernel
private theorem q151 : chunk151.all clean=true := by decide +kernel
private theorem q152 : chunk152.all clean=true := by decide +kernel
private theorem q153 : chunk153.all clean=true := by decide +kernel
private theorem q154 : chunk154.all clean=true := by decide +kernel
private theorem q155 : chunk155.all clean=true := by decide +kernel
private theorem q156 : chunk156.all clean=true := by decide +kernel
private theorem q157 : chunk157.all clean=true := by decide +kernel
private theorem q158 : chunk158.all clean=true := by decide +kernel
private theorem q159 : chunk159.all clean=true := by decide +kernel
private theorem q160 : chunk160.all clean=true := by decide +kernel
private theorem q161 : chunk161.all clean=true := by decide +kernel
private theorem q162 : chunk162.all clean=true := by decide +kernel
private theorem q163 : chunk163.all clean=true := by decide +kernel
private theorem q164 : chunk164.all clean=true := by decide +kernel
private theorem q165 : chunk165.all clean=true := by decide +kernel
private theorem q166 : chunk166.all clean=true := by decide +kernel
private theorem q167 : chunk167.all clean=true := by decide +kernel
private theorem q168 : chunk168.all clean=true := by decide +kernel
private theorem q169 : chunk169.all clean=true := by decide +kernel
private theorem q170 : chunk170.all clean=true := by decide +kernel
private theorem q171 : chunk171.all clean=true := by decide +kernel
private theorem q172 : chunk172.all clean=true := by decide +kernel
private theorem q173 : chunk173.all clean=true := by decide +kernel
private theorem q174 : chunk174.all clean=true := by decide +kernel
private theorem q175 : chunk175.all clean=true := by decide +kernel
private theorem q176 : chunk176.all clean=true := by decide +kernel
private theorem q177 : chunk177.all clean=true := by decide +kernel
private theorem q178 : chunk178.all clean=true := by decide +kernel
private theorem q179 : chunk179.all clean=true := by decide +kernel
private theorem q180 : chunk180.all clean=true := by decide +kernel
private theorem q181 : chunk181.all clean=true := by decide +kernel
private theorem q182 : chunk182.all clean=true := by decide +kernel
private theorem q183 : chunk183.all clean=true := by decide +kernel
private theorem q184 : chunk184.all clean=true := by decide +kernel
private theorem q185 : chunk185.all clean=true := by decide +kernel
private theorem q186 : chunk186.all clean=true := by decide +kernel
private theorem q187 : chunk187.all clean=true := by decide +kernel
private theorem q188 : chunk188.all clean=true := by decide +kernel
private theorem q189 : chunk189.all clean=true := by decide +kernel
private theorem q190 : chunk190.all clean=true := by decide +kernel
private theorem q191 : chunk191.all clean=true := by decide +kernel
private theorem q192 : chunk192.all clean=true := by decide +kernel
private theorem q193 : chunk193.all clean=true := by decide +kernel
private theorem q194 : chunk194.all clean=true := by decide +kernel
private theorem q195 : chunk195.all clean=true := by decide +kernel
private theorem q196 : chunk196.all clean=true := by decide +kernel
private theorem q197 : chunk197.all clean=true := by decide +kernel
private theorem q198 : chunk198.all clean=true := by decide +kernel
private theorem q199 : chunk199.all clean=true := by decide +kernel
private theorem q200 : chunk200.all clean=true := by decide +kernel
private theorem q201 : chunk201.all clean=true := by decide +kernel
private theorem q202 : chunk202.all clean=true := by decide +kernel
private theorem q203 : chunk203.all clean=true := by decide +kernel
private theorem q204 : chunk204.all clean=true := by decide +kernel
private theorem q205 : chunk205.all clean=true := by decide +kernel
private theorem q206 : chunk206.all clean=true := by decide +kernel
private theorem q207 : chunk207.all clean=true := by decide +kernel
private theorem q208 : chunk208.all clean=true := by decide +kernel
private theorem q209 : chunk209.all clean=true := by decide +kernel
private theorem q210 : chunk210.all clean=true := by decide +kernel
private theorem q211 : chunk211.all clean=true := by decide +kernel
private theorem q212 : chunk212.all clean=true := by decide +kernel
private theorem q213 : chunk213.all clean=true := by decide +kernel
private theorem q214 : chunk214.all clean=true := by decide +kernel
private theorem q215 : chunk215.all clean=true := by decide +kernel
private theorem q216 : chunk216.all clean=true := by decide +kernel
private theorem q217 : chunk217.all clean=true := by decide +kernel
private theorem q218 : chunk218.all clean=true := by decide +kernel
private theorem q219 : chunk219.all clean=true := by decide +kernel
private theorem q220 : chunk220.all clean=true := by decide +kernel
private theorem q221 : chunk221.all clean=true := by decide +kernel
private theorem q222 : chunk222.all clean=true := by decide +kernel
private theorem q223 : chunk223.all clean=true := by decide +kernel
private theorem q224 : chunk224.all clean=true := by decide +kernel
private theorem q225 : chunk225.all clean=true := by decide +kernel
private theorem q226 : chunk226.all clean=true := by decide +kernel
private theorem q227 : chunk227.all clean=true := by decide +kernel
private theorem q228 : chunk228.all clean=true := by decide +kernel
private theorem q229 : chunk229.all clean=true := by decide +kernel
private theorem q230 : chunk230.all clean=true := by decide +kernel
private theorem q231 : chunk231.all clean=true := by decide +kernel
private theorem q232 : chunk232.all clean=true := by decide +kernel
private theorem q233 : chunk233.all clean=true := by decide +kernel
private theorem q234 : chunk234.all clean=true := by decide +kernel
private theorem q235 : chunk235.all clean=true := by decide +kernel
private theorem q236 : chunk236.all clean=true := by decide +kernel
private theorem q237 : chunk237.all clean=true := by decide +kernel
private theorem q238 : chunk238.all clean=true := by decide +kernel
private theorem q239 : chunk239.all clean=true := by decide +kernel
private theorem q240 : chunk240.all clean=true := by decide +kernel
private theorem q241 : chunk241.all clean=true := by decide +kernel
private theorem q242 : chunk242.all clean=true := by decide +kernel
private theorem q243 : chunk243.all clean=true := by decide +kernel
private theorem q244 : chunk244.all clean=true := by decide +kernel
private theorem q245 : chunk245.all clean=true := by decide +kernel
private theorem q246 : chunk246.all clean=true := by decide +kernel
private theorem q247 : chunk247.all clean=true := by decide +kernel
private theorem q248 : chunk248.all clean=true := by decide +kernel
private theorem q249 : chunk249.all clean=true := by decide +kernel
private theorem q250 : chunk250.all clean=true := by decide +kernel
private theorem q251 : chunk251.all clean=true := by decide +kernel
private theorem q252 : chunk252.all clean=true := by decide +kernel
private theorem q253 : chunk253.all clean=true := by decide +kernel
private theorem q254 : chunk254.all clean=true := by decide +kernel
private theorem q255 : chunk255.all clean=true := by decide +kernel
private theorem q256 : chunk256.all clean=true := by decide +kernel
private theorem q257 : chunk257.all clean=true := by decide +kernel
private theorem q258 : chunk258.all clean=true := by decide +kernel
private theorem q259 : chunk259.all clean=true := by decide +kernel
private theorem q260 : chunk260.all clean=true := by decide +kernel
private theorem q261 : chunk261.all clean=true := by decide +kernel
private theorem q262 : chunk262.all clean=true := by decide +kernel
private theorem q263 : chunk263.all clean=true := by decide +kernel
private theorem q264 : chunk264.all clean=true := by decide +kernel
private theorem q265 : chunk265.all clean=true := by decide +kernel
private theorem q266 : chunk266.all clean=true := by decide +kernel
private theorem q267 : chunk267.all clean=true := by decide +kernel
private theorem q268 : chunk268.all clean=true := by decide +kernel
private theorem q269 : chunk269.all clean=true := by decide +kernel
private theorem q270 : chunk270.all clean=true := by decide +kernel
private theorem q271 : chunk271.all clean=true := by decide +kernel
private theorem q272 : chunk272.all clean=true := by decide +kernel
private theorem q273 : chunk273.all clean=true := by decide +kernel
private theorem q274 : chunk274.all clean=true := by decide +kernel
private theorem q275 : chunk275.all clean=true := by decide +kernel
private theorem q276 : chunk276.all clean=true := by decide +kernel
private theorem q277 : chunk277.all clean=true := by decide +kernel
private theorem q278 : chunk278.all clean=true := by decide +kernel
private theorem q279 : chunk279.all clean=true := by decide +kernel
private theorem q280 : chunk280.all clean=true := by decide +kernel
private theorem q281 : chunk281.all clean=true := by decide +kernel
private theorem q282 : chunk282.all clean=true := by decide +kernel
private theorem q283 : chunk283.all clean=true := by decide +kernel
private theorem q284 : chunk284.all clean=true := by decide +kernel
private theorem q285 : chunk285.all clean=true := by decide +kernel
private theorem q286 : chunk286.all clean=true := by decide +kernel
private theorem q287 : chunk287.all clean=true := by decide +kernel
private theorem q288 : chunk288.all clean=true := by decide +kernel
private theorem q289 : chunk289.all clean=true := by decide +kernel
private theorem q290 : chunk290.all clean=true := by decide +kernel
private theorem q291 : chunk291.all clean=true := by decide +kernel
private theorem q292 : chunk292.all clean=true := by decide +kernel
private theorem q293 : chunk293.all clean=true := by decide +kernel
private theorem q294 : chunk294.all clean=true := by decide +kernel
private theorem q295 : chunk295.all clean=true := by decide +kernel
private theorem q296 : chunk296.all clean=true := by decide +kernel
private theorem q297 : chunk297.all clean=true := by decide +kernel
private theorem q298 : chunk298.all clean=true := by decide +kernel
private theorem q299 : chunk299.all clean=true := by decide +kernel
private theorem q300 : chunk300.all clean=true := by decide +kernel
private theorem q301 : chunk301.all clean=true := by decide +kernel
private theorem q302 : chunk302.all clean=true := by decide +kernel
private theorem q303 : chunk303.all clean=true := by decide +kernel
private theorem q304 : chunk304.all clean=true := by decide +kernel
private theorem q305 : chunk305.all clean=true := by decide +kernel
private theorem q306 : chunk306.all clean=true := by decide +kernel
private theorem q307 : chunk307.all clean=true := by decide +kernel
private theorem q308 : chunk308.all clean=true := by decide +kernel
private theorem q309 : chunk309.all clean=true := by decide +kernel
private theorem q310 : chunk310.all clean=true := by decide +kernel
private theorem q311 : chunk311.all clean=true := by decide +kernel
private theorem q312 : chunk312.all clean=true := by decide +kernel
private theorem q313 : chunk313.all clean=true := by decide +kernel
private theorem q314 : chunk314.all clean=true := by decide +kernel
private theorem q315 : chunk315.all clean=true := by decide +kernel
private theorem q316 : chunk316.all clean=true := by decide +kernel
private theorem q317 : chunk317.all clean=true := by decide +kernel
private theorem q318 : chunk318.all clean=true := by decide +kernel
private theorem q319 : chunk319.all clean=true := by decide +kernel
private theorem q320 : chunk320.all clean=true := by decide +kernel
private theorem q321 : chunk321.all clean=true := by decide +kernel
private theorem q322 : chunk322.all clean=true := by decide +kernel
private theorem q323 : chunk323.all clean=true := by decide +kernel
private theorem q324 : chunk324.all clean=true := by decide +kernel
private theorem q325 : chunk325.all clean=true := by decide +kernel
private theorem q326 : chunk326.all clean=true := by decide +kernel
private theorem q327 : chunk327.all clean=true := by decide +kernel
private theorem q328 : chunk328.all clean=true := by decide +kernel
private theorem q329 : chunk329.all clean=true := by decide +kernel
private theorem q330 : chunk330.all clean=true := by decide +kernel
private theorem q331 : chunk331.all clean=true := by decide +kernel
private theorem q332 : chunk332.all clean=true := by decide +kernel
private theorem q333 : chunk333.all clean=true := by decide +kernel
private theorem q334 : chunk334.all clean=true := by decide +kernel
private theorem q335 : chunk335.all clean=true := by decide +kernel
private theorem q336 : chunk336.all clean=true := by decide +kernel
private theorem q337 : chunk337.all clean=true := by decide +kernel
private theorem q338 : chunk338.all clean=true := by decide +kernel
private theorem q339 : chunk339.all clean=true := by decide +kernel
private theorem q340 : chunk340.all clean=true := by decide +kernel
private theorem q341 : chunk341.all clean=true := by decide +kernel
private theorem q342 : chunk342.all clean=true := by decide +kernel
private theorem q343 : chunk343.all clean=true := by decide +kernel
private theorem q344 : chunk344.all clean=true := by decide +kernel
private theorem q345 : chunk345.all clean=true := by decide +kernel
private theorem q346 : chunk346.all clean=true := by decide +kernel
private theorem q347 : chunk347.all clean=true := by decide +kernel
private theorem q348 : chunk348.all clean=true := by decide +kernel
private theorem q349 : chunk349.all clean=true := by decide +kernel
private theorem q350 : chunk350.all clean=true := by decide +kernel
private theorem q351 : chunk351.all clean=true := by decide +kernel
private theorem q352 : chunk352.all clean=true := by decide +kernel
private theorem q353 : chunk353.all clean=true := by decide +kernel
private theorem q354 : chunk354.all clean=true := by decide +kernel
private theorem q355 : chunk355.all clean=true := by decide +kernel
private theorem q356 : chunk356.all clean=true := by decide +kernel
private theorem q357 : chunk357.all clean=true := by decide +kernel
private theorem q358 : chunk358.all clean=true := by decide +kernel
private theorem q359 : chunk359.all clean=true := by decide +kernel
private theorem q360 : chunk360.all clean=true := by decide +kernel
private theorem q361 : chunk361.all clean=true := by decide +kernel
private theorem q362 : chunk362.all clean=true := by decide +kernel
private theorem q363 : chunk363.all clean=true := by decide +kernel
private theorem q364 : chunk364.all clean=true := by decide +kernel
private theorem q365 : chunk365.all clean=true := by decide +kernel
private theorem q366 : chunk366.all clean=true := by decide +kernel
private theorem q367 : chunk367.all clean=true := by decide +kernel
private theorem q368 : chunk368.all clean=true := by decide +kernel
private theorem q369 : chunk369.all clean=true := by decide +kernel
private theorem q370 : chunk370.all clean=true := by decide +kernel
private theorem q371 : chunk371.all clean=true := by decide +kernel
private theorem q372 : chunk372.all clean=true := by decide +kernel
private theorem q373 : chunk373.all clean=true := by decide +kernel
private theorem q374 : chunk374.all clean=true := by decide +kernel
private theorem q375 : chunk375.all clean=true := by decide +kernel
private theorem q376 : chunk376.all clean=true := by decide +kernel
private theorem q377 : chunk377.all clean=true := by decide +kernel
private theorem q378 : chunk378.all clean=true := by decide +kernel
private theorem q379 : chunk379.all clean=true := by decide +kernel
private theorem q380 : chunk380.all clean=true := by decide +kernel
private theorem q381 : chunk381.all clean=true := by decide +kernel
private theorem q382 : chunk382.all clean=true := by decide +kernel
private theorem q383 : chunk383.all clean=true := by decide +kernel
private theorem q384 : chunk384.all clean=true := by decide +kernel
private theorem q385 : chunk385.all clean=true := by decide +kernel
private theorem q386 : chunk386.all clean=true := by decide +kernel
private theorem q387 : chunk387.all clean=true := by decide +kernel
private theorem q388 : chunk388.all clean=true := by decide +kernel
private theorem q389 : chunk389.all clean=true := by decide +kernel
private theorem q390 : chunk390.all clean=true := by decide +kernel
private theorem q391 : chunk391.all clean=true := by decide +kernel
private theorem q392 : chunk392.all clean=true := by decide +kernel
private theorem q393 : chunk393.all clean=true := by decide +kernel
private theorem q394 : chunk394.all clean=true := by decide +kernel
private theorem q395 : chunk395.all clean=true := by decide +kernel
private theorem q396 : chunk396.all clean=true := by decide +kernel
private theorem q397 : chunk397.all clean=true := by decide +kernel
private theorem q398 : chunk398.all clean=true := by decide +kernel
private theorem q399 : chunk399.all clean=true := by decide +kernel
private theorem q400 : chunk400.all clean=true := by decide +kernel
private theorem q401 : chunk401.all clean=true := by decide +kernel
private theorem q402 : chunk402.all clean=true := by decide +kernel
private theorem q403 : chunk403.all clean=true := by decide +kernel
private theorem q404 : chunk404.all clean=true := by decide +kernel
private theorem q405 : chunk405.all clean=true := by decide +kernel
private theorem q406 : chunk406.all clean=true := by decide +kernel
private theorem q407 : chunk407.all clean=true := by decide +kernel
private theorem q408 : chunk408.all clean=true := by decide +kernel
private theorem q409 : chunk409.all clean=true := by decide +kernel
private theorem q410 : chunk410.all clean=true := by decide +kernel
private theorem q411 : chunk411.all clean=true := by decide +kernel
private theorem q412 : chunk412.all clean=true := by decide +kernel
private theorem q413 : chunk413.all clean=true := by decide +kernel
private theorem q414 : chunk414.all clean=true := by decide +kernel
private theorem q415 : chunk415.all clean=true := by decide +kernel
private theorem q416 : chunk416.all clean=true := by decide +kernel
private theorem q417 : chunk417.all clean=true := by decide +kernel
private theorem q418 : chunk418.all clean=true := by decide +kernel
private theorem q419 : chunk419.all clean=true := by decide +kernel
private theorem q420 : chunk420.all clean=true := by decide +kernel
private theorem q421 : chunk421.all clean=true := by decide +kernel
private theorem q422 : chunk422.all clean=true := by decide +kernel
private theorem q423 : chunk423.all clean=true := by decide +kernel
private theorem q424 : chunk424.all clean=true := by decide +kernel
private theorem q425 : chunk425.all clean=true := by decide +kernel
private theorem q426 : chunk426.all clean=true := by decide +kernel
private theorem q427 : chunk427.all clean=true := by decide +kernel
private theorem q428 : chunk428.all clean=true := by decide +kernel
private theorem q429 : chunk429.all clean=true := by decide +kernel
private theorem q430 : chunk430.all clean=true := by decide +kernel
private theorem q431 : chunk431.all clean=true := by decide +kernel
private theorem q432 : chunk432.all clean=true := by decide +kernel
private theorem q433 : chunk433.all clean=true := by decide +kernel
private theorem q434 : chunk434.all clean=true := by decide +kernel
private theorem q435 : chunk435.all clean=true := by decide +kernel
private theorem q436 : chunk436.all clean=true := by decide +kernel
private theorem q437 : chunk437.all clean=true := by decide +kernel
private theorem q438 : chunk438.all clean=true := by decide +kernel
private theorem q439 : chunk439.all clean=true := by decide +kernel
private theorem q440 : chunk440.all clean=true := by decide +kernel
private theorem q441 : chunk441.all clean=true := by decide +kernel
private theorem q442 : chunk442.all clean=true := by decide +kernel
private theorem q443 : chunk443.all clean=true := by decide +kernel
private theorem q444 : chunk444.all clean=true := by decide +kernel
private theorem q445 : chunk445.all clean=true := by decide +kernel
private theorem q446 : chunk446.all clean=true := by decide +kernel
private theorem q447 : chunk447.all clean=true := by decide +kernel
private theorem q448 : chunk448.all clean=true := by decide +kernel
private theorem q449 : chunk449.all clean=true := by decide +kernel
private theorem q450 : chunk450.all clean=true := by decide +kernel
private theorem q451 : chunk451.all clean=true := by decide +kernel
private theorem q452 : chunk452.all clean=true := by decide +kernel
private theorem q453 : chunk453.all clean=true := by decide +kernel
private theorem q454 : chunk454.all clean=true := by decide +kernel
private theorem q455 : chunk455.all clean=true := by decide +kernel
private theorem q456 : chunk456.all clean=true := by decide +kernel
private theorem q457 : chunk457.all clean=true := by decide +kernel
private theorem q458 : chunk458.all clean=true := by decide +kernel
private theorem q459 : chunk459.all clean=true := by decide +kernel
private theorem q460 : chunk460.all clean=true := by decide +kernel
private theorem q461 : chunk461.all clean=true := by decide +kernel
private theorem q462 : chunk462.all clean=true := by decide +kernel
private theorem q463 : chunk463.all clean=true := by decide +kernel
private theorem q464 : chunk464.all clean=true := by decide +kernel
private theorem q465 : chunk465.all clean=true := by decide +kernel
private theorem q466 : chunk466.all clean=true := by decide +kernel
private theorem q467 : chunk467.all clean=true := by decide +kernel
private theorem q468 : chunk468.all clean=true := by decide +kernel
private theorem q469 : chunk469.all clean=true := by decide +kernel
private theorem q470 : chunk470.all clean=true := by decide +kernel
private theorem q471 : chunk471.all clean=true := by decide +kernel
private theorem q472 : chunk472.all clean=true := by decide +kernel
private theorem q473 : chunk473.all clean=true := by decide +kernel
private theorem q474 : chunk474.all clean=true := by decide +kernel
private theorem q475 : chunk475.all clean=true := by decide +kernel
private theorem q476 : chunk476.all clean=true := by decide +kernel
private theorem q477 : chunk477.all clean=true := by decide +kernel
private theorem q478 : chunk478.all clean=true := by decide +kernel
private theorem q479 : chunk479.all clean=true := by decide +kernel
private theorem q480 : chunk480.all clean=true := by decide +kernel
private theorem q481 : chunk481.all clean=true := by decide +kernel
private theorem q482 : chunk482.all clean=true := by decide +kernel
private theorem q483 : chunk483.all clean=true := by decide +kernel
private theorem q484 : chunk484.all clean=true := by decide +kernel
private theorem q485 : chunk485.all clean=true := by decide +kernel
private theorem q486 : chunk486.all clean=true := by decide +kernel
private theorem q487 : chunk487.all clean=true := by decide +kernel
private theorem q488 : chunk488.all clean=true := by decide +kernel
private theorem q489 : chunk489.all clean=true := by decide +kernel
private theorem q490 : chunk490.all clean=true := by decide +kernel
private theorem q491 : chunk491.all clean=true := by decide +kernel
private theorem q492 : chunk492.all clean=true := by decide +kernel
private theorem q493 : chunk493.all clean=true := by decide +kernel
private theorem q494 : chunk494.all clean=true := by decide +kernel
private theorem q495 : chunk495.all clean=true := by decide +kernel
private theorem q496 : chunk496.all clean=true := by decide +kernel
private theorem q497 : chunk497.all clean=true := by decide +kernel
private theorem q498 : chunk498.all clean=true := by decide +kernel
private theorem q499 : chunk499.all clean=true := by decide +kernel
private theorem q500 : chunk500.all clean=true := by decide +kernel
private theorem q501 : chunk501.all clean=true := by decide +kernel
private theorem q502 : chunk502.all clean=true := by decide +kernel
private theorem q503 : chunk503.all clean=true := by decide +kernel
private theorem q504 : chunk504.all clean=true := by decide +kernel
private theorem q505 : chunk505.all clean=true := by decide +kernel
private theorem q506 : chunk506.all clean=true := by decide +kernel
private theorem q507 : chunk507.all clean=true := by decide +kernel
private theorem q508 : chunk508.all clean=true := by decide +kernel
private theorem q509 : chunk509.all clean=true := by decide +kernel
private theorem q510 : chunk510.all clean=true := by decide +kernel
private theorem q511 : chunk511.all clean=true := by decide +kernel
private theorem q512 : chunk512.all clean=true := by decide +kernel
private theorem q513 : chunk513.all clean=true := by decide +kernel
private theorem q514 : chunk514.all clean=true := by decide +kernel
private theorem q515 : chunk515.all clean=true := by decide +kernel
private theorem q516 : chunk516.all clean=true := by decide +kernel
private theorem q517 : chunk517.all clean=true := by decide +kernel
private theorem q518 : chunk518.all clean=true := by decide +kernel
private theorem q519 : chunk519.all clean=true := by decide +kernel
private theorem q520 : chunk520.all clean=true := by decide +kernel
private theorem q521 : chunk521.all clean=true := by decide +kernel
private theorem q522 : chunk522.all clean=true := by decide +kernel
private theorem q523 : chunk523.all clean=true := by decide +kernel
private theorem q524 : chunk524.all clean=true := by decide +kernel
private theorem q525 : chunk525.all clean=true := by decide +kernel
private theorem q526 : chunk526.all clean=true := by decide +kernel
private theorem q527 : chunk527.all clean=true := by decide +kernel
private theorem q528 : chunk528.all clean=true := by decide +kernel
private theorem q529 : chunk529.all clean=true := by decide +kernel
private theorem q530 : chunk530.all clean=true := by decide +kernel
private theorem q531 : chunk531.all clean=true := by decide +kernel
private theorem q532 : chunk532.all clean=true := by decide +kernel
private theorem q533 : chunk533.all clean=true := by decide +kernel
private theorem q534 : chunk534.all clean=true := by decide +kernel
private theorem q535 : chunk535.all clean=true := by decide +kernel
private theorem q536 : chunk536.all clean=true := by decide +kernel
private theorem q537 : chunk537.all clean=true := by decide +kernel
private theorem q538 : chunk538.all clean=true := by decide +kernel
private theorem q539 : chunk539.all clean=true := by decide +kernel
private theorem q540 : chunk540.all clean=true := by decide +kernel
private theorem q541 : chunk541.all clean=true := by decide +kernel
private theorem q542 : chunk542.all clean=true := by decide +kernel
private theorem q543 : chunk543.all clean=true := by decide +kernel
private theorem q544 : chunk544.all clean=true := by decide +kernel
private theorem q545 : chunk545.all clean=true := by decide +kernel
private theorem q546 : chunk546.all clean=true := by decide +kernel
private theorem q547 : chunk547.all clean=true := by decide +kernel
private theorem q548 : chunk548.all clean=true := by decide +kernel
private theorem q549 : chunk549.all clean=true := by decide +kernel
private theorem q550 : chunk550.all clean=true := by decide +kernel
private theorem q551 : chunk551.all clean=true := by decide +kernel
private theorem q552 : chunk552.all clean=true := by decide +kernel
private theorem q553 : chunk553.all clean=true := by decide +kernel
private theorem q554 : chunk554.all clean=true := by decide +kernel
private theorem q555 : chunk555.all clean=true := by decide +kernel
private theorem q556 : chunk556.all clean=true := by decide +kernel
private theorem q557 : chunk557.all clean=true := by decide +kernel
private theorem q558 : chunk558.all clean=true := by decide +kernel
private theorem q559 : chunk559.all clean=true := by decide +kernel
private theorem q560 : chunk560.all clean=true := by decide +kernel
private theorem q561 : chunk561.all clean=true := by decide +kernel
private theorem q562 : chunk562.all clean=true := by decide +kernel
private theorem q563 : chunk563.all clean=true := by decide +kernel
private theorem q564 : chunk564.all clean=true := by decide +kernel
private theorem q565 : chunk565.all clean=true := by decide +kernel
private theorem q566 : chunk566.all clean=true := by decide +kernel
private theorem q567 : chunk567.all clean=true := by decide +kernel
private theorem q568 : chunk568.all clean=true := by decide +kernel
private theorem q569 : chunk569.all clean=true := by decide +kernel
private theorem q570 : chunk570.all clean=true := by decide +kernel
private theorem q571 : chunk571.all clean=true := by decide +kernel
private theorem q572 : chunk572.all clean=true := by decide +kernel
private theorem q573 : chunk573.all clean=true := by decide +kernel
private theorem q574 : chunk574.all clean=true := by decide +kernel
private theorem q575 : chunk575.all clean=true := by decide +kernel
private theorem q576 : chunk576.all clean=true := by decide +kernel
private theorem q577 : chunk577.all clean=true := by decide +kernel
private theorem q578 : chunk578.all clean=true := by decide +kernel
private theorem q579 : chunk579.all clean=true := by decide +kernel
private theorem q580 : chunk580.all clean=true := by decide +kernel
private theorem q581 : chunk581.all clean=true := by decide +kernel
private theorem q582 : chunk582.all clean=true := by decide +kernel
private theorem q583 : chunk583.all clean=true := by decide +kernel
private theorem q584 : chunk584.all clean=true := by decide +kernel
private theorem q585 : chunk585.all clean=true := by decide +kernel
private theorem q586 : chunk586.all clean=true := by decide +kernel
private theorem q587 : chunk587.all clean=true := by decide +kernel
private theorem q588 : chunk588.all clean=true := by decide +kernel
private theorem q589 : chunk589.all clean=true := by decide +kernel
private theorem q590 : chunk590.all clean=true := by decide +kernel
private theorem q591 : chunk591.all clean=true := by decide +kernel
private theorem q592 : chunk592.all clean=true := by decide +kernel
private theorem q593 : chunk593.all clean=true := by decide +kernel
private theorem q594 : chunk594.all clean=true := by decide +kernel
private theorem q595 : chunk595.all clean=true := by decide +kernel
private theorem q596 : chunk596.all clean=true := by decide +kernel
private theorem q597 : chunk597.all clean=true := by decide +kernel
private theorem q598 : chunk598.all clean=true := by decide +kernel
private theorem q599 : chunk599.all clean=true := by decide +kernel
private theorem q600 : chunk600.all clean=true := by decide +kernel
private theorem q601 : chunk601.all clean=true := by decide +kernel
private theorem q602 : chunk602.all clean=true := by decide +kernel
private theorem q603 : chunk603.all clean=true := by decide +kernel
private theorem q604 : chunk604.all clean=true := by decide +kernel
private theorem q605 : chunk605.all clean=true := by decide +kernel
private theorem q606 : chunk606.all clean=true := by decide +kernel
private theorem q607 : chunk607.all clean=true := by decide +kernel
private theorem q608 : chunk608.all clean=true := by decide +kernel
private theorem q609 : chunk609.all clean=true := by decide +kernel
private theorem q610 : chunk610.all clean=true := by decide +kernel
private theorem q611 : chunk611.all clean=true := by decide +kernel
private theorem q612 : chunk612.all clean=true := by decide +kernel
private theorem q613 : chunk613.all clean=true := by decide +kernel
private theorem q614 : chunk614.all clean=true := by decide +kernel
private theorem q615 : chunk615.all clean=true := by decide +kernel
private theorem q616 : chunk616.all clean=true := by decide +kernel
private theorem q617 : chunk617.all clean=true := by decide +kernel
private theorem q618 : chunk618.all clean=true := by decide +kernel
private theorem q619 : chunk619.all clean=true := by decide +kernel
private theorem q620 : chunk620.all clean=true := by decide +kernel
private theorem p0 : Clear Row314CompFiveGraph.part0.get := (ag (a:=119) (ag (a:=90) (ag (a:=52) (ag (a:=20) (cg q0) (ag (a:=18) (cg q1) (cg q2))) (ag (a:=11) (cg q3) (ag (a:=15) (cg q4) (cg q5)))) (ag (a:=14) (ag (a:=4) (cg q6) (ag (a:=5) (cg q7) (cg q8))) (ag (a:=4) (cg q9) (ag (a:=5) (cg q10) (cg q11))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg q12) (ag (a:=6) (cg q13) (cg q14))) (ag (a:=5) (cg q15) (ag (a:=5) (cg q16) (cg q17)))) (ag (a:=16) (ag (a:=5) (cg q18) (ag (a:=5) (cg q19) (cg q20))) (ag (a:=6) (cg q21) (ag (a:=8) (cg q22) (cg q23))))))
private theorem p1 : Clear Row314CompFiveGraph.part1.get := (ag (a:=77) (ag (a:=36) (ag (a:=16) (ag (a:=5) (cg q24) (ag (a:=5) (cg q25) (cg q26))) (ag (a:=6) (cg q27) (ag (a:=5) (cg q28) (cg q29)))) (ag (a:=23) (ag (a:=7) (cg q30) (ag (a:=8) (cg q31) (cg q32))) (ag (a:=7) (cg q33) (ag (a:=6) (cg q34) (cg q35))))) (ag (a:=57) (ag (a:=22) (ag (a:=7) (cg q36) (ag (a:=10) (cg q37) (cg q38))) (ag (a:=7) (cg q39) (ag (a:=17) (cg q40) (cg q41)))) (ag (a:=43) (ag (a:=16) (cg q42) (ag (a:=14) (cg q43) (cg q44))) (ag (a:=10) (cg q45) (ag (a:=7) (cg q46) (cg q47))))))
private theorem p2 : Clear Row314CompFiveGraph.part2.get := (ag (a:=147) (ag (a:=59) (ag (a:=32) (ag (a:=5) (cg q48) (ag (a:=9) (cg q49) (cg q50))) (ag (a:=12) (cg q51) (ag (a:=6) (cg q52) (cg q53)))) (ag (a:=44) (ag (a:=17) (cg q54) (ag (a:=16) (cg q55) (cg q56))) (ag (a:=10) (cg q57) (ag (a:=15) (cg q58) (cg q59))))) (ag (a:=63) (ag (a:=39) (ag (a:=10) (cg q60) (ag (a:=12) (cg q61) (cg q62))) (ag (a:=9) (cg q63) (ag (a:=8) (cg q64) (cg q65)))) (ag (a:=31) (ag (a:=8) (cg q66) (ag (a:=12) (cg q67) (cg q68))) (ag (a:=14) (cg q69) (ag (a:=15) (cg q70) (cg q71))))))
private theorem p3 : Clear Row314CompFiveGraph.part3.get := (ag (a:=125) (ag (a:=75) (ag (a:=38) (ag (a:=13) (cg q72) (ag (a:=11) (cg q73) (cg q74))) (ag (a:=19) (cg q75) (ag (a:=9) (cg q76) (cg q77)))) (ag (a:=27) (ag (a:=7) (cg q78) (ag (a:=10) (cg q79) (cg q80))) (ag (a:=7) (cg q81) (ag (a:=7) (cg q82) (cg q83))))) (ag (a:=55) (ag (a:=28) (ag (a:=9) (cg q84) (ag (a:=9) (cg q85) (cg q86))) (ag (a:=10) (cg q87) (ag (a:=9) (cg q88) (cg q89)))) (ag (a:=22) (ag (a:=9) (cg q90) (ag (a:=6) (cg q91) (cg q92))) (ag (a:=9) (cg q93) (ag (a:=12) (cg q94) (cg q95))))))
private theorem p4 : Clear Row314CompFiveGraph.part4.get := (ag (a:=142) (ag (a:=58) (ag (a:=24) (ag (a:=5) (cg q96) (ag (a:=6) (cg q97) (cg q98))) (ag (a:=11) (cg q99) (ag (a:=13) (cg q100) (cg q101)))) (ag (a:=54) (ag (a:=19) (cg q102) (ag (a:=16) (cg q103) (cg q104))) (ag (a:=13) (cg q105) (ag (a:=7) (cg q106) (cg q107))))) (ag (a:=66) (ag (a:=32) (ag (a:=13) (cg q108) (ag (a:=7) (cg q109) (cg q110))) (ag (a:=10) (cg q111) (ag (a:=15) (cg q112) (cg q113)))) (ag (a:=31) (ag (a:=12) (cg q114) (ag (a:=11) (cg q115) (cg q116))) (ag (a:=10) (cg q117) (ag (a:=6) (cg q118) (cg q119))))))
private theorem p5 : Clear Row314CompFiveGraph.part5.get := (ag (a:=159) (ag (a:=70) (ag (a:=38) (ag (a:=10) (cg q120) (ag (a:=16) (cg q121) (cg q122))) (ag (a:=9) (cg q123) (ag (a:=14) (cg q124) (cg q125)))) (ag (a:=47) (ag (a:=15) (cg q126) (ag (a:=17) (cg q127) (cg q128))) (ag (a:=13) (cg q129) (ag (a:=13) (cg q130) (cg q131))))) (ag (a:=83) (ag (a:=37) (ag (a:=12) (cg q132) (ag (a:=12) (cg q133) (cg q134))) (ag (a:=17) (cg q135) (ag (a:=16) (cg q136) (cg q137)))) (ag (a:=33) (ag (a:=9) (cg q138) (ag (a:=10) (cg q139) (cg q140))) (ag (a:=9) (cg q141) (ag (a:=9) (cg q142) (cg q143))))))
private theorem p6 : Clear Row314CompFiveGraph.part6.get := (ag (a:=173) (ag (a:=78) (ag (a:=37) (ag (a:=12) (cg q144) (ag (a:=14) (cg q145) (cg q146))) (ag (a:=14) (cg q147) (ag (a:=14) (cg q148) (cg q149)))) (ag (a:=45) (ag (a:=13) (cg q150) (ag (a:=15) (cg q151) (cg q152))) (ag (a:=15) (cg q153) (ag (a:=15) (cg q154) (cg q155))))) (ag (a:=75) (ag (a:=39) (ag (a:=20) (cg q156) (ag (a:=9) (cg q157) (cg q158))) (ag (a:=13) (cg q159) (ag (a:=12) (cg q160) (cg q161)))) (ag (a:=26) (ag (a:=8) (cg q162) (ag (a:=7) (cg q163) (cg q164))) (ag (a:=9) (cg q165) (ag (a:=8) (cg q166) (cg q167))))))
private theorem p7 : Clear Row314CompFiveGraph.part7.get := (ag (a:=98) (ag (a:=44) (ag (a:=22) (ag (a:=7) (cg q168) (ag (a:=7) (cg q169) (cg q170))) (ag (a:=7) (cg q171) (ag (a:=7) (cg q172) (cg q173)))) (ag (a:=19) (ag (a:=6) (cg q174) (ag (a:=7) (cg q175) (cg q176))) (ag (a:=9) (cg q177) (ag (a:=8) (cg q178) (cg q179))))) (ag (a:=96) (ag (a:=55) (ag (a:=18) (cg q180) (ag (a:=17) (cg q181) (cg q182))) (ag (a:=11) (cg q183) (ag (a:=17) (cg q184) (cg q185)))) (ag (a:=24) (ag (a:=14) (cg q186) (ag (a:=6) (cg q187) (cg q188))) (ag (a:=13) (cg q189) (ag (a:=6) (cg q190) (cg q191))))))
private theorem p8 : Clear Row314CompFiveGraph.part8.get := (ag (a:=90) (ag (a:=47) (ag (a:=27) (ag (a:=4) (cg q192) (ag (a:=7) (cg q193) (cg q194))) (ag (a:=8) (cg q195) (ag (a:=5) (cg q196) (cg q197)))) (ag (a:=23) (ag (a:=7) (cg q198) (ag (a:=7) (cg q199) (cg q200))) (ag (a:=10) (cg q201) (ag (a:=5) (cg q202) (cg q203))))) (ag (a:=30) (ag (a:=14) (ag (a:=4) (cg q204) (ag (a:=5) (cg q205) (cg q206))) (ag (a:=5) (cg q207) (ag (a:=6) (cg q208) (cg q209)))) (ag (a:=13) (ag (a:=5) (cg q210) (ag (a:=4) (cg q211) (cg q212))) (ag (a:=5) (cg q213) (ag (a:=5) (cg q214) (cg q215))))))
private theorem p9 : Clear Row314CompFiveGraph.part9.get := (ag (a:=67) (ag (a:=32) (ag (a:=18) (ag (a:=6) (cg q216) (ag (a:=5) (cg q217) (cg q218))) (ag (a:=5) (cg q219) (ag (a:=4) (cg q220) (cg q221)))) (ag (a:=14) (ag (a:=4) (cg q222) (ag (a:=5) (cg q223) (cg q224))) (ag (a:=5) (cg q225) (ag (a:=7) (cg q226) (cg q227))))) (ag (a:=38) (ag (a:=22) (ag (a:=10) (cg q228) (ag (a:=6) (cg q229) (cg q230))) (ag (a:=6) (cg q231) (ag (a:=5) (cg q232) (cg q233)))) (ag (a:=15) (ag (a:=5) (cg q234) (ag (a:=5) (cg q235) (cg q236))) (ag (a:=7) (cg q237) (ag (a:=8) (cg q238) (cg q239))))))
private theorem p10 : Clear Row314CompFiveGraph.part10.get := (ag (a:=95) (ag (a:=53) (ag (a:=31) (ag (a:=10) (cg q240) (ag (a:=12) (cg q241) (cg q242))) (ag (a:=9) (cg q243) (ag (a:=6) (cg q244) (cg q245)))) (ag (a:=21) (ag (a:=10) (cg q246) (ag (a:=5) (cg q247) (cg q248))) (ag (a:=5) (cg q249) (ag (a:=6) (cg q250) (cg q251))))) (ag (a:=52) (ag (a:=27) (ag (a:=7) (cg q252) (ag (a:=11) (cg q253) (cg q254))) (ag (a:=6) (cg q255) (ag (a:=14) (cg q256) (cg q257)))) (ag (a:=20) (ag (a:=9) (cg q258) (ag (a:=6) (cg q259) (cg q260))) (ag (a:=7) (cg q261) (ag (a:=6) (cg q262) (cg q263))))))
private theorem p11 : Clear Row314CompFiveGraph.part11.get := (ag (a:=80) (ag (a:=44) (ag (a:=25) (ag (a:=8) (cg q264) (ag (a:=12) (cg q265) (cg q266))) (ag (a:=6) (cg q267) (ag (a:=8) (cg q268) (cg q269)))) (ag (a:=18) (ag (a:=6) (cg q270) (ag (a:=5) (cg q271) (cg q272))) (ag (a:=5) (cg q273) (ag (a:=6) (cg q274) (cg q275))))) (ag (a:=41) (ag (a:=21) (ag (a:=8) (cg q276) (ag (a:=7) (cg q277) (cg q278))) (ag (a:=7) (cg q279) (ag (a:=7) (cg q280) (cg q281)))) (ag (a:=19) (ag (a:=7) (cg q282) (ag (a:=6) (cg q283) (cg q284))) (ag (a:=4) (cg q285) (ag (a:=6) (cg q286) (cg q287))))))
private theorem p12 : Clear Row314CompFiveGraph.part12.get := (ag (a:=94) (ag (a:=52) (ag (a:=22) (ag (a:=8) (cg q288) (ag (a:=7) (cg q289) (cg q290))) (ag (a:=9) (cg q291) (ag (a:=9) (cg q292) (cg q293)))) (ag (a:=24) (ag (a:=10) (cg q294) (ag (a:=8) (cg q295) (cg q296))) (ag (a:=6) (cg q297) (ag (a:=6) (cg q298) (cg q299))))) (ag (a:=37) (ag (a:=21) (ag (a:=6) (cg q300) (ag (a:=9) (cg q301) (cg q302))) (ag (a:=5) (cg q303) (ag (a:=6) (cg q304) (cg q305)))) (ag (a:=17) (ag (a:=5) (cg q306) (ag (a:=5) (cg q307) (cg q308))) (ag (a:=7) (cg q309) (ag (a:=6) (cg q310) (cg q311))))))
private theorem p13 : Clear Row314CompFiveGraph.part13.get := (ag (a:=95) (ag (a:=43) (ag (a:=14) (ag (a:=5) (cg q312) (ag (a:=4) (cg q313) (cg q314))) (ag (a:=8) (cg q315) (ag (a:=9) (cg q316) (cg q317)))) (ag (a:=29) (ag (a:=8) (cg q318) (ag (a:=10) (cg q319) (cg q320))) (ag (a:=8) (cg q321) (ag (a:=7) (cg q322) (cg q323))))) (ag (a:=49) (ag (a:=24) (ag (a:=7) (cg q324) (ag (a:=7) (cg q325) (cg q326))) (ag (a:=8) (cg q327) (ag (a:=9) (cg q328) (cg q329)))) (ag (a:=23) (ag (a:=9) (cg q330) (ag (a:=7) (cg q331) (cg q332))) (ag (a:=8) (cg q333) (ag (a:=8) (cg q334) (cg q335))))))
private theorem p14 : Clear Row314CompFiveGraph.part14.get := (ag (a:=99) (ag (a:=40) (ag (a:=22) (ag (a:=7) (cg q336) (ag (a:=8) (cg q337) (cg q338))) (ag (a:=6) (cg q339) (ag (a:=5) (cg q340) (cg q341)))) (ag (a:=30) (ag (a:=8) (cg q342) (ag (a:=12) (cg q343) (cg q344))) (ag (a:=8) (cg q345) (ag (a:=10) (cg q346) (cg q347))))) (ag (a:=57) (ag (a:=35) (ag (a:=10) (cg q348) (ag (a:=9) (cg q349) (cg q350))) (ag (a:=6) (cg q351) (ag (a:=7) (cg q352) (cg q353)))) (ag (a:=22) (ag (a:=7) (cg q354) (ag (a:=7) (cg q355) (cg q356))) (ag (a:=8) (cg q357) (ag (a:=8) (cg q358) (cg q359))))))
private theorem p15 : Clear Row314CompFiveGraph.part15.get := (ag (a:=62) (ag (a:=29) (ag (a:=16) (ag (a:=7) (cg q360) (ag (a:=4) (cg q361) (cg q362))) (ag (a:=5) (cg q363) (ag (a:=3) (cg q364) (cg q365)))) (ag (a:=17) (ag (a:=4) (cg q366) (ag (a:=8) (cg q367) (cg q368))) (ag (a:=5) (cg q369) (ag (a:=6) (cg q370) (cg q371))))) (ag (a:=44) (ag (a:=15) (ag (a:=6) (cg q372) (ag (a:=5) (cg q373) (cg q374))) (ag (a:=9) (cg q375) (ag (a:=10) (cg q376) (cg q377)))) (ag (a:=33) (ag (a:=12) (cg q378) (ag (a:=11) (cg q379) (cg q380))) (ag (a:=10) (cg q381) (ag (a:=6) (cg q382) (cg q383))))))
private theorem p16 : Clear Row314CompFiveGraph.part16.get := (ag (a:=64) (ag (a:=34) (ag (a:=20) (ag (a:=8) (cg q384) (ag (a:=7) (cg q385) (cg q386))) (ag (a:=5) (cg q387) (ag (a:=5) (cg q388) (cg q389)))) (ag (a:=16) (ag (a:=5) (cg q390) (ag (a:=6) (cg q391) (cg q392))) (ag (a:=6) (cg q393) (ag (a:=4) (cg q394) (cg q395))))) (ag (a:=27) (ag (a:=12) (ag (a:=4) (cg q396) (ag (a:=4) (cg q397) (cg q398))) (ag (a:=5) (cg q399) (ag (a:=5) (cg q400) (cg q401)))) (ag (a:=17) (ag (a:=6) (cg q402) (ag (a:=6) (cg q403) (cg q404))) (ag (a:=5) (cg q405) (ag (a:=4) (cg q406) (cg q407))))))
private theorem p17 : Clear Row314CompFiveGraph.part17.get := (ag (a:=69) (ag (a:=32) (ag (a:=14) (ag (a:=4) (cg q408) (ag (a:=4) (cg q409) (cg q410))) (ag (a:=5) (cg q411) (ag (a:=5) (cg q412) (cg q413)))) (ag (a:=20) (ag (a:=8) (cg q414) (ag (a:=6) (cg q415) (cg q416))) (ag (a:=7) (cg q417) (ag (a:=5) (cg q418) (cg q419))))) (ag (a:=34) (ag (a:=17) (ag (a:=7) (cg q420) (ag (a:=5) (cg q421) (cg q422))) (ag (a:=5) (cg q423) (ag (a:=6) (cg q424) (cg q425)))) (ag (a:=23) (ag (a:=7) (cg q426) (ag (a:=9) (cg q427) (cg q428))) (ag (a:=8) (cg q429) (ag (a:=11) (cg q430) (cg q431))))))
private theorem p18 : Clear Row314CompFiveGraph.part18.get := (ag (a:=84) (ag (a:=42) (ag (a:=20) (ag (a:=7) (cg q432) (ag (a:=6) (cg q433) (cg q434))) (ag (a:=6) (cg q435) (ag (a:=9) (cg q436) (cg q437)))) (ag (a:=20) (ag (a:=6) (cg q438) (ag (a:=7) (cg q439) (cg q440))) (ag (a:=8) (cg q441) (ag (a:=6) (cg q442) (cg q443))))) (ag (a:=45) (ag (a:=21) (ag (a:=7) (cg q444) (ag (a:=9) (cg q445) (cg q446))) (ag (a:=6) (cg q447) (ag (a:=8) (cg q448) (cg q449)))) (ag (a:=17) (ag (a:=5) (cg q450) (ag (a:=5) (cg q451) (cg q452))) (ag (a:=6) (cg q453) (ag (a:=8) (cg q454) (cg q455))))))
private theorem p19 : Clear Row314CompFiveGraph.part19.get := (ag (a:=71) (ag (a:=34) (ag (a:=18) (ag (a:=7) (cg q456) (ag (a:=6) (cg q457) (cg q458))) (ag (a:=6) (cg q459) (ag (a:=5) (cg q460) (cg q461)))) (ag (a:=19) (ag (a:=8) (cg q462) (ag (a:=5) (cg q463) (cg q464))) (ag (a:=7) (cg q465) (ag (a:=5) (cg q466) (cg q467))))) (ag (a:=36) (ag (a:=18) (ag (a:=7) (cg q468) (ag (a:=6) (cg q469) (cg q470))) (ag (a:=6) (cg q471) (ag (a:=6) (cg q472) (cg q473)))) (ag (a:=20) (ag (a:=5) (cg q474) (ag (a:=7) (cg q475) (cg q476))) (ag (a:=5) (cg q477) (ag (a:=8) (cg q478) (cg q479))))))
private theorem p20 : Clear Row314CompFiveGraph.part20.get := (ag (a:=86) (ag (a:=42) (ag (a:=20) (ag (a:=6) (cg q480) (ag (a:=6) (cg q481) (cg q482))) (ag (a:=7) (cg q483) (ag (a:=8) (cg q484) (cg q485)))) (ag (a:=19) (ag (a:=5) (cg q486) (ag (a:=8) (cg q487) (cg q488))) (ag (a:=7) (cg q489) (ag (a:=8) (cg q490) (cg q491))))) (ag (a:=45) (ag (a:=25) (ag (a:=7) (cg q492) (ag (a:=8) (cg q493) (cg q494))) (ag (a:=7) (cg q495) (ag (a:=6) (cg q496) (cg q497)))) (ag (a:=18) (ag (a:=7) (cg q498) (ag (a:=6) (cg q499) (cg q500))) (ag (a:=8) (cg q501) (ag (a:=6) (cg q502) (cg q503))))))
private theorem p21 : Clear Row314CompFiveGraph.part21.get := (ag (a:=86) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg q504) (ag (a:=9) (cg q505) (cg q506))) (ag (a:=8) (cg q507) (ag (a:=9) (cg q508) (cg q509)))) (ag (a:=17) (ag (a:=6) (cg q510) (ag (a:=6) (cg q511) (cg q512))) (ag (a:=7) (cg q513) (ag (a:=8) (cg q514) (cg q515))))) (ag (a:=27) (ag (a:=14) (ag (a:=6) (cg q516) (ag (a:=4) (cg q517) (cg q518))) (ag (a:=3) (cg q519) (ag (a:=5) (cg q520) (cg q521)))) (ag (a:=15) (ag (a:=6) (cg q522) (ag (a:=5) (cg q523) (cg q524))) (ag (a:=4) (cg q525) (ag (a:=5) (cg q526) (cg q527))))))
private theorem p22 : Clear Row314CompFiveGraph.part22.get := (ag (a:=82) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg q528) (ag (a:=9) (cg q529) (cg q530))) (ag (a:=9) (cg q531) (ag (a:=8) (cg q532) (cg q533)))) (ag (a:=18) (ag (a:=7) (cg q534) (ag (a:=6) (cg q535) (cg q536))) (ag (a:=6) (cg q537) (ag (a:=6) (cg q538) (cg q539))))) (ag (a:=28) (ag (a:=15) (ag (a:=5) (cg q540) (ag (a:=5) (cg q541) (cg q542))) (ag (a:=4) (cg q543) (ag (a:=4) (cg q544) (cg q545)))) (ag (a:=14) (ag (a:=4) (cg q546) (ag (a:=5) (cg q547) (cg q548))) (ag (a:=5) (cg q549) (ag (a:=6) (cg q550) (cg q551))))))
private theorem p23 : Clear Row314CompFiveGraph.part23.get := (ag (a:=83) (ag (a:=37) (ag (a:=18) (ag (a:=8) (cg q552) (ag (a:=5) (cg q553) (cg q554))) (ag (a:=5) (cg q555) (ag (a:=6) (cg q556) (cg q557)))) (ag (a:=23) (ag (a:=11) (cg q558) (ag (a:=7) (cg q559) (cg q560))) (ag (a:=7) (cg q561) (ag (a:=9) (cg q562) (cg q563))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg q564) (ag (a:=6) (cg q565) (cg q566))) (ag (a:=5) (cg q567) (ag (a:=5) (cg q568) (cg q569)))) (ag (a:=22) (ag (a:=9) (cg q570) (ag (a:=6) (cg q571) (cg q572))) (ag (a:=6) (cg q573) (ag (a:=7) (cg q574) (cg q575))))))
private theorem p24 : Clear Row314CompFiveGraph.part24.get := (ag (a:=80) (ag (a:=36) (ag (a:=19) (ag (a:=6) (cg q576) (ag (a:=7) (cg q577) (cg q578))) (ag (a:=5) (cg q579) (ag (a:=7) (cg q580) (cg q581)))) (ag (a:=21) (ag (a:=7) (cg q582) (ag (a:=6) (cg q583) (cg q584))) (ag (a:=8) (cg q585) (ag (a:=7) (cg q586) (cg q587))))) (ag (a:=41) (ag (a:=20) (ag (a:=6) (cg q588) (ag (a:=8) (cg q589) (cg q590))) (ag (a:=8) (cg q591) (ag (a:=7) (cg q592) (cg q593)))) (ag (a:=22) (ag (a:=7) (cg q594) (ag (a:=7) (cg q595) (cg q596))) (ag (a:=9) (cg q597) (ag (a:=8) (cg q598) (cg q599))))))
private theorem p25 : Clear Row314CompFiveGraph.part25.get := (ag (a:=56) (ag (a:=25) (ag (a:=13) (ag (a:=7) (cg q600) (cg q601)) (ag (a:=3) (cg q602) (ag (a:=4) (cg q603) (cg q604)))) (ag (a:=8) (ag (a:=4) (cg q605) (cg q606)) (ag (a:=7) (cg q607) (ag (a:=6) (cg q608) (cg q609))))) (ag (a:=28) (ag (a:=12) (ag (a:=7) (cg q610) (cg q611)) (ag (a:=5) (cg q612) (ag (a:=5) (cg q613) (cg q614)))) (ag (a:=16) (ag (a:=6) (cg q615) (ag (a:=5) (cg q616) (cg q617))) (ag (a:=6) (cg q618) (ag (a:=6) (cg q619) (cg q620))))))
private theorem bookOK : Clear Row314CompFiveGraph.book.get := (ag (a:=2825) (ag (a:=1479) (ag (a:=674) (ag (a:=189) p0 (ag (a:=199) p1 p2)) (ag (a:=232) p3 (ag (a:=263) p4 p5))) (ag (a:=687) (ag (a:=297) p6 (ag (a:=241) p7 p8)) (ag (a:=332) (ag (a:=141) p9 p10) (ag (a:=159) p11 p12)))) (ag (a:=995) (ag (a:=555) (ag (a:=190) p13 (ag (a:=203) p14 p15)) (ag (a:=121) p16 (ag (a:=151) p17 p18))) (ag (a:=460) (ag (a:=147) p19 (ag (a:=170) p20 p21)) (ag (a:=300) (ag (a:=142) p22 p23) (ag (a:=168) p24 p25)))))




private theorem excluded {i u c : ℕ} (used : Row314CompFiveGraph.Used i u c) : ¬In target c := by
  induction used with
  | @primitive i u n e found mem bare =>
    have good := List.all_eq_true.mp (bookOK i n found) e mem
    have sep : disjoint e.gate.form.constant e.gate.form.slope target=true := by
      simpa [edge,bare] using good
    exact disjoint_sound sep u
  | via _ _ _ _ _ _ _ ih => exact ih

/-- A terminal always has a primitive ancestor. Every primitive misses this phase. -/
theorem no_terminal {b : ℕ} (r : b%95551488 = 69597586) (h : ℕ) :
    ¬Row314CostedPointed.terminal h b := by
  rintro ⟨z,_,used,_⟩
  apply excluded used
  change b%95551488 = 69597586%95551488
  exact r.trans (by decide +kernel)

#print axioms no_terminal
end CollatzConjecture.Row314RunFiveNoTerminal
