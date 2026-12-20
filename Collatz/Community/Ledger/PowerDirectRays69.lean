import Collatz.Community.Ledger.PowerDirectMask

/-!
# Marked rays 2/3/18/23/24/31/35/38/39: 69 subcharts Safe check

Charts: ray2/3 (18*m, r+m*j) m=254803968 r=46352530/131287186 j=0..17
(indices 0..35); ray24 (27*m, r+m*j) m=1391569403904 r=387773469586
j=0..26 (36..62); singles ray18/23/31/35/38/39 (63..68).
rows=PowerDirectMask.rows, book=Row314CompFiveGraph.book.
Context n-533204f2af.

RESULT: 20/69 charts pass Safe fully (indices [36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 50, 51, 52, 55, 56, 57, 59, 60, 61], all ray24
subcharts); 49 fail. All-69 probe: 11 failing leaves chunk1,8,10,79,
123,186,372,395,397,465,591; other 610 leaves pass. Per-chart probe
90 failures: chunk186 fails all ray2/3 (0..35) and all singles
(63..68); chunk10+79 fail ray2/3 even j (indices 0,2,..16,19,21,..35);
chunk1+8 fail singles 63,64; chunk372+465 fail 40; chunk591 fails 42;
chunk465 fails 49,58; chunk397 fails 53; chunk123 fails 54;
chunk395 fails 62. Exact fail theorems below; clear theorems for the
20 passing ray24 subcharts via PowerDirectPullback.unmarked.
No new rows invented; failing list localizes witness/new-row search.
-/
namespace CollatzConjecture.PowerDirectRays69
open PowerDirectPullback (Safe Chart join leaf node)
open Row314CompFiveData
open PowerThreadPair (Marked)
set_option maxRecDepth 90000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 4096

def subcharts : List Chart :=
  [(4586471424,46352530), (4586471424,301156498), (4586471424,555960466), (4586471424,810764434), (4586471424,1065568402), (4586471424,1320372370), (4586471424,1575176338), (4586471424,1829980306), (4586471424,2084784274), (4586471424,2339588242), (4586471424,2594392210), (4586471424,2849196178), (4586471424,3104000146), (4586471424,3358804114), (4586471424,3613608082), (4586471424,3868412050), (4586471424,4123216018), (4586471424,4378019986), (4586471424,131287186), (4586471424,386091154), (4586471424,640895122), (4586471424,895699090), (4586471424,1150503058), (4586471424,1405307026), (4586471424,1660110994), (4586471424,1914914962), (4586471424,2169718930), (4586471424,2424522898), (4586471424,2679326866), (4586471424,2934130834), (4586471424,3188934802), (4586471424,3443738770), (4586471424,3698542738), (4586471424,3953346706), (4586471424,4208150674), (4586471424,4462954642), (37572373905408,387773469586), (37572373905408,1779342873490), (37572373905408,3170912277394), (37572373905408,4562481681298), (37572373905408,5954051085202), (37572373905408,7345620489106), (37572373905408,8737189893010), (37572373905408,10128759296914), (37572373905408,11520328700818), (37572373905408,12911898104722), (37572373905408,14303467508626), (37572373905408,15695036912530), (37572373905408,17086606316434), (37572373905408,18478175720338), (37572373905408,19869745124242), (37572373905408,21261314528146), (37572373905408,22652883932050), (37572373905408,24044453335954), (37572373905408,25436022739858), (37572373905408,26827592143762), (37572373905408,28219161547666), (37572373905408,29610730951570), (37572373905408,31002300355474), (37572373905408,32393869759378), (37572373905408,33785439163282), (37572373905408,35177008567186), (37572373905408,36568577971090), (1174136684544,213592458898), (1174136684544,604971353746), (5283615080448,961166065042), (5283615080448,2722371091858), (9393093476352,1708739671186), (9393093476352,4839770829970)]

theorem subSafe1 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem subSafe2 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem subSafe4 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem subSafe6 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

theorem subSafe8 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

theorem subSafe9 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

theorem subSafe10 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

theorem subSafe11 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

theorem subSafe12 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

theorem subSafe13 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

theorem subSafe14 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

theorem subSafe17 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem subSafe18 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem subSafe20 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem subSafe21 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem subSafe22 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem subSafe23 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem subSafe25 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

def passcharts : List Chart :=
  [(37572373905408,387773469586), (37572373905408,1779342873490), (37572373905408,3170912277394), (37572373905408,4562481681298), (37572373905408,7345620489106), (37572373905408,10128759296914), (37572373905408,11520328700818), (37572373905408,12911898104722), (37572373905408,14303467508626), (37572373905408,15695036912530), (37572373905408,17086606316434), (37572373905408,19869745124242), (37572373905408,21261314528146), (37572373905408,22652883932050), (37572373905408,26827592143762), (37572373905408,28219161547666), (37572373905408,29610730951570), (37572373905408,32393869759378), (37572373905408,33785439163282), (37572373905408,35177008567186)]

theorem passSafe0 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

theorem passSafe1 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem passSafe2 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem passSafe3 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

theorem passSafe4 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem passSafe5 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

theorem passSafe6 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

theorem passSafe7 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))

theorem passSafe8 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

theorem passSafe9 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

theorem passSafe10 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

theorem passSafe11 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

theorem passSafe12 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

theorem passSafe13 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

theorem passSafe14 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

theorem passSafe15 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

theorem passSafe16 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))

theorem passSafe17 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem passSafe18 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem passSafe19 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

theorem passSafe20 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem passSafe21 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem passSafe22 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem passSafe23 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem passSafe24 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

theorem passSafe25 : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

theorem passSafe : Safe passcharts PowerDirectMask.rows Row314CompFiveGraph.book :=
  (join (join (join (join passSafe0 (join passSafe1 passSafe2)) (join passSafe3 (join passSafe4 passSafe5))) (join (join passSafe6 (join passSafe7 passSafe8)) (join (join passSafe9 passSafe10) (join passSafe11 passSafe12)))) (join (join (join passSafe13 (join passSafe14 passSafe15)) (join passSafe16 (join passSafe17 passSafe18))) (join (join passSafe19 (join passSafe20 passSafe21)) (join (join passSafe22 passSafe23) (join passSafe24 passSafe25)))))

theorem clear36 (s : ℕ) : ¬Marked (387773469586+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=387773469586) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear37 (s : ℕ) : ¬Marked (1779342873490+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=1779342873490) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear38 (s : ℕ) : ¬Marked (3170912277394+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=3170912277394) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear39 (s : ℕ) : ¬Marked (4562481681298+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=4562481681298) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear41 (s : ℕ) : ¬Marked (7345620489106+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=7345620489106) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear43 (s : ℕ) : ¬Marked (10128759296914+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=10128759296914) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear44 (s : ℕ) : ¬Marked (11520328700818+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=11520328700818) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear45 (s : ℕ) : ¬Marked (12911898104722+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=12911898104722) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear46 (s : ℕ) : ¬Marked (14303467508626+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=14303467508626) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear47 (s : ℕ) : ¬Marked (15695036912530+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=15695036912530) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear48 (s : ℕ) : ¬Marked (17086606316434+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=17086606316434) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear50 (s : ℕ) : ¬Marked (19869745124242+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=19869745124242) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear51 (s : ℕ) : ¬Marked (21261314528146+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=21261314528146) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear52 (s : ℕ) : ¬Marked (22652883932050+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=22652883932050) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear55 (s : ℕ) : ¬Marked (26827592143762+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=26827592143762) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear56 (s : ℕ) : ¬Marked (28219161547666+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=28219161547666) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear57 (s : ℕ) : ¬Marked (29610730951570+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=29610730951570) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear59 (s : ℕ) : ¬Marked (32393869759378+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=32393869759378) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear60 (s : ℕ) : ¬Marked (33785439163282+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=33785439163282) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear61 (s : ℕ) : ¬Marked (35177008567186+37572373905408*s) :=
  PowerDirectPullback.unmarked (m:=37572373905408) (r:=35177008567186) passSafe PowerDirectMask.outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

/-! Exact per-chart failures for the 11 failing leaves. -/
theorem chunk1_fail_63 : chunk1.all (node [(1174136684544,213592458898)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk1_fail_64 : chunk1.all (node [(1174136684544,604971353746)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk8_fail_63 : chunk8.all (node [(1174136684544,213592458898)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk8_fail_64 : chunk8.all (node [(1174136684544,604971353746)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_0 : chunk10.all (node [(4586471424,46352530)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_2 : chunk10.all (node [(4586471424,555960466)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_4 : chunk10.all (node [(4586471424,1065568402)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_6 : chunk10.all (node [(4586471424,1575176338)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_8 : chunk10.all (node [(4586471424,2084784274)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_10 : chunk10.all (node [(4586471424,2594392210)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_12 : chunk10.all (node [(4586471424,3104000146)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_14 : chunk10.all (node [(4586471424,3613608082)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_16 : chunk10.all (node [(4586471424,4123216018)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_19 : chunk10.all (node [(4586471424,386091154)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_21 : chunk10.all (node [(4586471424,895699090)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_23 : chunk10.all (node [(4586471424,1405307026)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_25 : chunk10.all (node [(4586471424,1914914962)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_27 : chunk10.all (node [(4586471424,2424522898)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_29 : chunk10.all (node [(4586471424,2934130834)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_31 : chunk10.all (node [(4586471424,3443738770)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_33 : chunk10.all (node [(4586471424,3953346706)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk10_fail_35 : chunk10.all (node [(4586471424,4462954642)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_0 : chunk79.all (node [(4586471424,46352530)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_2 : chunk79.all (node [(4586471424,555960466)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_4 : chunk79.all (node [(4586471424,1065568402)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_6 : chunk79.all (node [(4586471424,1575176338)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_8 : chunk79.all (node [(4586471424,2084784274)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_10 : chunk79.all (node [(4586471424,2594392210)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_12 : chunk79.all (node [(4586471424,3104000146)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_14 : chunk79.all (node [(4586471424,3613608082)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_16 : chunk79.all (node [(4586471424,4123216018)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_19 : chunk79.all (node [(4586471424,386091154)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_21 : chunk79.all (node [(4586471424,895699090)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_23 : chunk79.all (node [(4586471424,1405307026)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_25 : chunk79.all (node [(4586471424,1914914962)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_27 : chunk79.all (node [(4586471424,2424522898)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_29 : chunk79.all (node [(4586471424,2934130834)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_31 : chunk79.all (node [(4586471424,3443738770)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_33 : chunk79.all (node [(4586471424,3953346706)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk79_fail_35 : chunk79.all (node [(4586471424,4462954642)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk123_fail_54 : chunk123.all (node [(37572373905408,25436022739858)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_0 : chunk186.all (node [(4586471424,46352530)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_1 : chunk186.all (node [(4586471424,301156498)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_2 : chunk186.all (node [(4586471424,555960466)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_3 : chunk186.all (node [(4586471424,810764434)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_4 : chunk186.all (node [(4586471424,1065568402)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_5 : chunk186.all (node [(4586471424,1320372370)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_6 : chunk186.all (node [(4586471424,1575176338)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_7 : chunk186.all (node [(4586471424,1829980306)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_8 : chunk186.all (node [(4586471424,2084784274)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_9 : chunk186.all (node [(4586471424,2339588242)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_10 : chunk186.all (node [(4586471424,2594392210)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_11 : chunk186.all (node [(4586471424,2849196178)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_12 : chunk186.all (node [(4586471424,3104000146)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_13 : chunk186.all (node [(4586471424,3358804114)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_14 : chunk186.all (node [(4586471424,3613608082)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_15 : chunk186.all (node [(4586471424,3868412050)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_16 : chunk186.all (node [(4586471424,4123216018)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_17 : chunk186.all (node [(4586471424,4378019986)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_18 : chunk186.all (node [(4586471424,131287186)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_19 : chunk186.all (node [(4586471424,386091154)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_20 : chunk186.all (node [(4586471424,640895122)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_21 : chunk186.all (node [(4586471424,895699090)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_22 : chunk186.all (node [(4586471424,1150503058)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_23 : chunk186.all (node [(4586471424,1405307026)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_24 : chunk186.all (node [(4586471424,1660110994)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_25 : chunk186.all (node [(4586471424,1914914962)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_26 : chunk186.all (node [(4586471424,2169718930)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_27 : chunk186.all (node [(4586471424,2424522898)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_28 : chunk186.all (node [(4586471424,2679326866)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_29 : chunk186.all (node [(4586471424,2934130834)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_30 : chunk186.all (node [(4586471424,3188934802)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_31 : chunk186.all (node [(4586471424,3443738770)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_32 : chunk186.all (node [(4586471424,3698542738)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_33 : chunk186.all (node [(4586471424,3953346706)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_34 : chunk186.all (node [(4586471424,4208150674)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_35 : chunk186.all (node [(4586471424,4462954642)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_63 : chunk186.all (node [(1174136684544,213592458898)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_64 : chunk186.all (node [(1174136684544,604971353746)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_65 : chunk186.all (node [(5283615080448,961166065042)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_66 : chunk186.all (node [(5283615080448,2722371091858)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_67 : chunk186.all (node [(9393093476352,1708739671186)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_68 : chunk186.all (node [(9393093476352,4839770829970)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk372_fail_40 : chunk372.all (node [(37572373905408,5954051085202)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk395_fail_62 : chunk395.all (node [(37572373905408,36568577971090)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk397_fail_53 : chunk397.all (node [(37572373905408,24044453335954)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk465_fail_40 : chunk465.all (node [(37572373905408,5954051085202)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk465_fail_49 : chunk465.all (node [(37572373905408,18478175720338)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk465_fail_58 : chunk465.all (node [(37572373905408,31002300355474)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk591_fail_42 : chunk591.all (node [(37572373905408,8737189893010)] PowerDirectMask.rows) = false := by decide +kernel

#print axioms passSafe
#print axioms clear36
#print axioms chunk186_fail_0
end CollatzConjecture.PowerDirectRays69
