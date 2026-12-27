import Collatz.Community.Ledger.PowerDirectMask

/-!
# Marked ray0/1: 64 refined subcharts Safe check — exact failure list (thinking-e)

Subcharts (32*m, r0+m*j) and (32*m, r1+m*j), j=0..31, m=143327232,
r0=26073298, r1=73849042, rows=PowerDirectMask.rows,
book=Row314CompFiveGraph.book. Context n-533204f2af.

Address correction: ray0 b=169400530+m*t satisfies
b % (32*m) = r0 + m*((t+1) % 32), so subchart residue r0+m*j covers
t = j-1 (mod 32) (j=0 covers t=31), not t=j as delegated. Same
64-chart set, labels shifted. Ray1 identical with r1.

RESULT: 0/64 subcharts pass. chunk186 (valid186, part7) fails for
EVERY one of the 64 charts individually; chunk405 (valid405, part16)
fails exactly for chart i=28 (ray0 j=28, residue 4039235794, t=27)
and i=49 (ray1 j=17, residue 2510411986, t=16), and passes the
other 62. The other 619 book leaves pass for all 64 charts together:
subSafe0..6,8..15,17..25 below. No clearRay theorem is claimed;
new rows/witnesses must first fix chunk186 for every chart.
-/
namespace CollatzConjecture.PowerDirectRay01
open PowerDirectPullback (Safe Chart join leaf node)
open Row314CompFiveData
open PowerThreadPair (Marked)
set_option maxRecDepth 90000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 4096

def subcharts : List Chart :=
  [(4586471424,26073298), (4586471424,169400530), (4586471424,312727762), (4586471424,456054994), (4586471424,599382226), (4586471424,742709458), (4586471424,886036690), (4586471424,1029363922), (4586471424,1172691154), (4586471424,1316018386), (4586471424,1459345618), (4586471424,1602672850), (4586471424,1746000082), (4586471424,1889327314), (4586471424,2032654546), (4586471424,2175981778), (4586471424,2319309010), (4586471424,2462636242), (4586471424,2605963474), (4586471424,2749290706), (4586471424,2892617938), (4586471424,3035945170), (4586471424,3179272402), (4586471424,3322599634), (4586471424,3465926866), (4586471424,3609254098), (4586471424,3752581330), (4586471424,3895908562), (4586471424,4039235794), (4586471424,4182563026), (4586471424,4325890258), (4586471424,4469217490), (4586471424,73849042), (4586471424,217176274), (4586471424,360503506), (4586471424,503830738), (4586471424,647157970), (4586471424,790485202), (4586471424,933812434), (4586471424,1077139666), (4586471424,1220466898), (4586471424,1363794130), (4586471424,1507121362), (4586471424,1650448594), (4586471424,1793775826), (4586471424,1937103058), (4586471424,2080430290), (4586471424,2223757522), (4586471424,2367084754), (4586471424,2510411986), (4586471424,2653739218), (4586471424,2797066450), (4586471424,2940393682), (4586471424,3083720914), (4586471424,3227048146), (4586471424,3370375378), (4586471424,3513702610), (4586471424,3657029842), (4586471424,3800357074), (4586471424,3943684306), (4586471424,4087011538), (4586471424,4230338770), (4586471424,4373666002), (4586471424,4516993234)]

theorem subSafe0 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

theorem subSafe1 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem subSafe2 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem subSafe3 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

theorem subSafe4 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem subSafe5 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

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

theorem subSafe15 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

theorem subSafe17 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem subSafe18 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem subSafe19 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

theorem subSafe20 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem subSafe21 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem subSafe22 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem subSafe23 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem subSafe24 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

theorem subSafe25 : Safe subcharts PowerDirectMask.rows Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))


/-! Exact per-chart failures/passes for the two failing leaves. -/
theorem chunk186_fail_0 : chunk186.all (node [(4586471424,26073298)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_1 : chunk186.all (node [(4586471424,169400530)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_2 : chunk186.all (node [(4586471424,312727762)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_3 : chunk186.all (node [(4586471424,456054994)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_4 : chunk186.all (node [(4586471424,599382226)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_5 : chunk186.all (node [(4586471424,742709458)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_6 : chunk186.all (node [(4586471424,886036690)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_7 : chunk186.all (node [(4586471424,1029363922)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_8 : chunk186.all (node [(4586471424,1172691154)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_9 : chunk186.all (node [(4586471424,1316018386)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_10 : chunk186.all (node [(4586471424,1459345618)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_11 : chunk186.all (node [(4586471424,1602672850)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_12 : chunk186.all (node [(4586471424,1746000082)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_13 : chunk186.all (node [(4586471424,1889327314)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_14 : chunk186.all (node [(4586471424,2032654546)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_15 : chunk186.all (node [(4586471424,2175981778)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_16 : chunk186.all (node [(4586471424,2319309010)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_17 : chunk186.all (node [(4586471424,2462636242)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_18 : chunk186.all (node [(4586471424,2605963474)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_19 : chunk186.all (node [(4586471424,2749290706)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_20 : chunk186.all (node [(4586471424,2892617938)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_21 : chunk186.all (node [(4586471424,3035945170)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_22 : chunk186.all (node [(4586471424,3179272402)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_23 : chunk186.all (node [(4586471424,3322599634)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_24 : chunk186.all (node [(4586471424,3465926866)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_25 : chunk186.all (node [(4586471424,3609254098)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_26 : chunk186.all (node [(4586471424,3752581330)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_27 : chunk186.all (node [(4586471424,3895908562)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_28 : chunk186.all (node [(4586471424,4039235794)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_29 : chunk186.all (node [(4586471424,4182563026)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_30 : chunk186.all (node [(4586471424,4325890258)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_31 : chunk186.all (node [(4586471424,4469217490)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_32 : chunk186.all (node [(4586471424,73849042)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_33 : chunk186.all (node [(4586471424,217176274)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_34 : chunk186.all (node [(4586471424,360503506)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_35 : chunk186.all (node [(4586471424,503830738)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_36 : chunk186.all (node [(4586471424,647157970)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_37 : chunk186.all (node [(4586471424,790485202)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_38 : chunk186.all (node [(4586471424,933812434)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_39 : chunk186.all (node [(4586471424,1077139666)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_40 : chunk186.all (node [(4586471424,1220466898)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_41 : chunk186.all (node [(4586471424,1363794130)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_42 : chunk186.all (node [(4586471424,1507121362)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_43 : chunk186.all (node [(4586471424,1650448594)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_44 : chunk186.all (node [(4586471424,1793775826)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_45 : chunk186.all (node [(4586471424,1937103058)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_46 : chunk186.all (node [(4586471424,2080430290)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_47 : chunk186.all (node [(4586471424,2223757522)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_48 : chunk186.all (node [(4586471424,2367084754)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_49 : chunk186.all (node [(4586471424,2510411986)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_50 : chunk186.all (node [(4586471424,2653739218)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_51 : chunk186.all (node [(4586471424,2797066450)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_52 : chunk186.all (node [(4586471424,2940393682)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_53 : chunk186.all (node [(4586471424,3083720914)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_54 : chunk186.all (node [(4586471424,3227048146)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_55 : chunk186.all (node [(4586471424,3370375378)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_56 : chunk186.all (node [(4586471424,3513702610)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_57 : chunk186.all (node [(4586471424,3657029842)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_58 : chunk186.all (node [(4586471424,3800357074)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_59 : chunk186.all (node [(4586471424,3943684306)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_60 : chunk186.all (node [(4586471424,4087011538)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_61 : chunk186.all (node [(4586471424,4230338770)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_62 : chunk186.all (node [(4586471424,4373666002)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk186_fail_63 : chunk186.all (node [(4586471424,4516993234)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk405_pass_0 : chunk405.all (node [(4586471424,26073298)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_1 : chunk405.all (node [(4586471424,169400530)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_2 : chunk405.all (node [(4586471424,312727762)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_3 : chunk405.all (node [(4586471424,456054994)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_4 : chunk405.all (node [(4586471424,599382226)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_5 : chunk405.all (node [(4586471424,742709458)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_6 : chunk405.all (node [(4586471424,886036690)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_7 : chunk405.all (node [(4586471424,1029363922)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_8 : chunk405.all (node [(4586471424,1172691154)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_9 : chunk405.all (node [(4586471424,1316018386)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_10 : chunk405.all (node [(4586471424,1459345618)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_11 : chunk405.all (node [(4586471424,1602672850)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_12 : chunk405.all (node [(4586471424,1746000082)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_13 : chunk405.all (node [(4586471424,1889327314)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_14 : chunk405.all (node [(4586471424,2032654546)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_15 : chunk405.all (node [(4586471424,2175981778)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_16 : chunk405.all (node [(4586471424,2319309010)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_17 : chunk405.all (node [(4586471424,2462636242)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_18 : chunk405.all (node [(4586471424,2605963474)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_19 : chunk405.all (node [(4586471424,2749290706)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_20 : chunk405.all (node [(4586471424,2892617938)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_21 : chunk405.all (node [(4586471424,3035945170)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_22 : chunk405.all (node [(4586471424,3179272402)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_23 : chunk405.all (node [(4586471424,3322599634)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_24 : chunk405.all (node [(4586471424,3465926866)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_25 : chunk405.all (node [(4586471424,3609254098)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_26 : chunk405.all (node [(4586471424,3752581330)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_27 : chunk405.all (node [(4586471424,3895908562)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_fail_28 : chunk405.all (node [(4586471424,4039235794)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk405_pass_29 : chunk405.all (node [(4586471424,4182563026)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_30 : chunk405.all (node [(4586471424,4325890258)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_31 : chunk405.all (node [(4586471424,4469217490)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_32 : chunk405.all (node [(4586471424,73849042)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_33 : chunk405.all (node [(4586471424,217176274)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_34 : chunk405.all (node [(4586471424,360503506)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_35 : chunk405.all (node [(4586471424,503830738)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_36 : chunk405.all (node [(4586471424,647157970)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_37 : chunk405.all (node [(4586471424,790485202)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_38 : chunk405.all (node [(4586471424,933812434)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_39 : chunk405.all (node [(4586471424,1077139666)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_40 : chunk405.all (node [(4586471424,1220466898)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_41 : chunk405.all (node [(4586471424,1363794130)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_42 : chunk405.all (node [(4586471424,1507121362)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_43 : chunk405.all (node [(4586471424,1650448594)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_44 : chunk405.all (node [(4586471424,1793775826)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_45 : chunk405.all (node [(4586471424,1937103058)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_46 : chunk405.all (node [(4586471424,2080430290)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_47 : chunk405.all (node [(4586471424,2223757522)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_48 : chunk405.all (node [(4586471424,2367084754)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_fail_49 : chunk405.all (node [(4586471424,2510411986)] PowerDirectMask.rows) = false := by decide +kernel
theorem chunk405_pass_50 : chunk405.all (node [(4586471424,2653739218)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_51 : chunk405.all (node [(4586471424,2797066450)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_52 : chunk405.all (node [(4586471424,2940393682)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_53 : chunk405.all (node [(4586471424,3083720914)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_54 : chunk405.all (node [(4586471424,3227048146)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_55 : chunk405.all (node [(4586471424,3370375378)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_56 : chunk405.all (node [(4586471424,3513702610)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_57 : chunk405.all (node [(4586471424,3657029842)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_58 : chunk405.all (node [(4586471424,3800357074)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_59 : chunk405.all (node [(4586471424,3943684306)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_60 : chunk405.all (node [(4586471424,4087011538)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_61 : chunk405.all (node [(4586471424,4230338770)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_62 : chunk405.all (node [(4586471424,4373666002)] PowerDirectMask.rows) = true := by decide +kernel
theorem chunk405_pass_63 : chunk405.all (node [(4586471424,4516993234)] PowerDirectMask.rows) = true := by decide +kernel

#print axioms subSafe0
#print axioms chunk186_fail_0
#print axioms chunk405_fail_28
#print axioms chunk405_pass_0
end CollatzConjecture.PowerDirectRay01
