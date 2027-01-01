import Collatz.Community.Ledger.PowerThreadClass

namespace CollatzConjecture.PowerGate504Mask
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open Row314CheckedSegments (Segment)
open ThreeHeightSixGateCertificates (Form value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CompFiveData
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000

/-- A common residue for the target gate and all its depth-seven siblings in t ≡ 25 mod 128. -/
def charts : List (ℕ × ℕ) := [(71663616,33325138)]
def clear (f : Form) : Bool :=
  charts.all (fun c => decide (Avoids f.constant f.slope c.1 c.2))

def node (n : Node) : Bool := (primitiveForms n.edges).all clear

def Safe {header : Header} {start count : ℕ} (book : Segment header start count) : Prop :=
  ∀ i n, book.get i = some n → node n = true

theorem leaf {header : Header} {start : ℕ} {nodes : List Node}
    (ok : Row314EnvelopeFootprintBatch.check header start nodes = true)
    (data : nodes.all node = true) : Safe (Row314CheckedSegments.ofList ok) := by
  intro i n found
  exact List.all_eq_true.mp data n (List.mem_of_getElem? found)

theorem join {header : Header} {start a b : ℕ} {l : Segment header start a} {r : Segment header (start+a) b}
    (ls : Safe l) (rs : Safe r) : Safe (Row314CheckedSegments.append l r) := by
  intro i n found
  change (if i<a then l.get i else r.get (i-a)) = some n at found
  split at found
  · exact ls _ _ found
  · exact rs _ _ found

theorem bare_form {header : Header} {start count : ℕ} {book : Segment header start count}
    (ok : Safe book) {i u c : ℕ} (hit : Row314AffineTerminals.Terminal book.get header i u c) :
    ∃ f : Form, clear f = true ∧ ∃ z, c=value f z := by
  induction hit with
  | @primitive i u n e found mem bare =>
    have member : e.gate.form ∈ primitiveForms n.edges :=
      List.mem_filterMap.mpr ⟨e,mem,by simp [primitiveForm,bare]⟩
    exact ⟨_, List.all_eq_true.mp (ok _ _ found) e.gate.form member, u, rfl⟩
  | via _ _ _ _ _ _ _ ih => exact ih


theorem terminals {header : Header} {start count : ℕ} {book : Segment header start count}
    (ok : Safe book) {i u b : ℕ} (hit : Row314AffineTerminals.Terminal book.get header i u b)
    {m r : ℕ} (reg : (m,r) ∈ charts) : b % m ≠ r := by
  obtain ⟨f,checked,z,rfl⟩ := bare_form ok hit
  exact avoids_at (of_decide_eq_true (List.all_eq_true.mp checked (m,r) reg)) z

theorem safe0 : Safe Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

theorem safe1 : Safe Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem safe2 : Safe Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem safe3 : Safe Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

theorem safe4 : Safe Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem safe5 : Safe Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

theorem safe6 : Safe Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

theorem safe7 : Safe Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))

theorem safe8 : Safe Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

theorem safe9 : Safe Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

theorem safe10 : Safe Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

theorem safe11 : Safe Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

theorem safe12 : Safe Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

theorem safe13 : Safe Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

theorem safe14 : Safe Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

theorem safe15 : Safe Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

theorem safe16 : Safe Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))

theorem safe17 : Safe Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem safe18 : Safe Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem safe19 : Safe Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

theorem safe20 : Safe Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem safe21 : Safe Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem safe22 : Safe Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem safe23 : Safe Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem safe24 : Safe Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

theorem safe25 : Safe Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

theorem safe : Safe Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))

theorem no_use {i u b : ℕ} (address : b%71663616=33325138) :
    ¬Row314CompFiveGraph.Used i u b := by
  intro hit
  exact terminals safe hit (List.mem_singleton_self _) address

open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)

theorem unmarked {b : ℕ} (extra : ℕ → Prop)
    (address : b%71663616=33325138) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra b := by
  rintro ⟨_,h,_,_,_,⟨z,_,used,_⟩,_⟩
  exact no_use address used

#print axioms safe
#print axioms no_use
#print axioms unmarked
end CollatzConjecture.PowerGate504Mask


/-!
# Actual six-caller requests near the power-window buyer

The last step of Shield is either a direct request, a transition, or a
purchase at a common parameter. On this chart only one gate in the third
case is possible. Its three compatible tickets are identified below.
-/
namespace CollatzConjecture.PowerGate504Demand
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootOne (Ticket)
open Row314FootInterior (Receipt)
open Row314FootRank (b729_504)
open Row314IndependentOwnOne (replace243_148 replace729_676 replace2187_1855)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank Source)
open ThreeLowPairRank (Q)
open PowerThreadLine (Joined Separated)
open PowerThreadPair (Marked ray)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 4096

def InChart (b : ℕ) : Prop := b%286654464=104988754
def G (t : ℕ) := 18641790802+11019960576*t
def C (t : ℕ) := 5682610+3359232*t
def A (n : ℕ) := G (5017+8192*n)
def D (n : ℕ) := G (355225+524288*n)
def Left (b : ℕ) : Prop := (∃ n, b=A n) ∨ (∃ n, b=D n)
def On (b : ℕ) : Prop := Left b ∨ ∃ n, b=ray n

def pick (f : Form) (g : Gate) :=
  decide ((Avoids g.form.constant g.form.slope 286654464 104988754 ∨
           (f.constant=5682610 ∧ f.slope=3359232 ∧
            g.form.constant=18641790802 ∧ g.form.slope=11019960576)) ∧
          Avoids g.form.constant g.form.slope 1719926784 1379608498)

theorem gates {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (pick f)=true := by
  cases h <;> decide +kernel

def away (r : Receipt) :=
  decide (Avoids r.gate.form.constant r.gate.form.slope 286654464 104988754)

theorem receipts {f : Form} {rs : List Receipt}
    (h : Row314ConditionalInterior.Registered f rs) : rs.all away=true := by
  cases h <;> decide +kernel

def offer (r : Ticket) :=
  let a:=r.gate.form.constant
  let d:=r.gate.form.slope
  decide (Avoids a d 1719926784 1379608498 ∨
    (a=60762034 ∧ d=37748736) ∨
    (a=4656670642 ∧ d=2415919104) ∨
    (a=220197234610 ∧ d=77309411328))

theorem tickets {rs : List Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all offer=true := by
  cases h <;> decide +kernel

theorem no_direct {b : ℕ} (h : Row314RepriceLower.DirectImages b) :
    b%286654464≠104988754 := by
  cases h <;> exact avoids_at (by decide +kernel) _

theorem no_image {c : ℕ} (h : Row314TwoFamilyLower.SixImages c) :
    c%1719926784≠1379608498 := by
  cases h <;> exact avoids_at (by decide +kernel) _

theorem no_transition {a b : ℕ}
    (h : Row314ConditionalInterior.Transition a b) : ¬InChart b := by
  obtain ⟨_,f,rs,reg,r,mem,t,_,rfl⟩:=h
  have off : away r=true := List.all_eq_true.mp (receipts reg) r mem
  unfold away at off
  exact avoids_at (of_decide_eq_true off) t

theorem parameter {t : ℕ} (h : InChart (G t)) : t%512=409 := by
  unfold InChart G at h
  have eq : 19683*t+512*15788 =
      19683*409+512*((18641790802+11019960576*t)/286654464) := by omega
  have k : 19683*t ≡ 19683*409 [MOD 512] := by
    have a:=congrArg (fun v : ℕ => v%512) eq
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using a
  exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 512 19683=1 by decide) k

theorem forced {b : ℕ} (h : InChart b) (sh : Shield b) :
    ∃ n, b=G (409+512*n) ∧ CheapSix (C (409+512*n)) := by
  cases sh with
  | next _ tr => exact (no_transition tr h).elim
  | seed _ q =>
    rcases q with a|⟨c,cheap,f,gs,book,g,mem,t,ec,eb⟩
    · exact (no_direct a h).elim
    have ok : pick f g=true := List.all_eq_true.mp (gates book) g mem
    unfold pick at ok
    rcases (of_decide_eq_true ok).1 with off | ⟨ca,cd,ga,gd⟩
    · rw [eb] at h
      exact (avoids_at off t h).elim
    unfold value at ec eb
    rw [ca,cd] at ec
    rw [ga,gd] at eb
    change b=G t at eb
    change c=C t at ec
    have u:=parameter (eb ▸ h : InChart (G t))
    refine ⟨t/512,?_,?_⟩
    · rw [← show t=409+512*(t/512) by omega]
      exact eb
    rw [← show t=409+512*(t/512) by omega,← ec]
    exact cheap

theorem rule {n j a b q : ℕ} (coprime : Nat.gcd q 729=1)
    (eq : 729*n + q*j = 729*a + q*b) : n ≡ a [MOD q] := by
  apply Nat.ModEq.cancel_left_of_coprime coprime
  have e:=congrArg (fun v : ℕ => v%q) eq
  simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using e

theorem choice {n : ℕ} (off : CheapSix (C (409+512*n))) :
    n%16=9 ∨ n%1024=693 ∨ n%32768=22467 := by
  have h : C (409+512*n)%1719926784=1379608498 := by unfold C;omega
  rcases off with ⟨_,rs,book,r,mem,t,eq⟩|⟨_,c,f,gs,b,g,mem,t,_,eq⟩|img
  · have ok : offer r=true := List.all_eq_true.mp (tickets book) r mem
    unfold offer at ok
    dsimp only at ok
    rcases of_decide_eq_true ok with no|⟨a,d⟩|⟨a,d⟩|⟨a,d⟩
    · rw [eq] at h
      exact (avoids_at no t h).elim
    · unfold value C at eq
      rw [a,d] at eq
      exact .inl (rule (n:=n) (q:=16) (a:=9) (j:=445) (b:=t) (by decide) (by omega))
    · unfold value C at eq
      rw [a,d] at eq
      exact .inr (.inl (rule (n:=n) (q:=1024) (a:=693) (j:=492) (b:=t)
        (by decide) (by omega)))
    unfold value C at eq
    rw [a,d] at eq
    exact .inr (.inr (rule (n:=n) (q:=32768) (a:=22467) (j:=497) (b:=t)
      (by decide) (by omega)))
  · have ok : pick f g=true := List.all_eq_true.mp (gates b) g mem
    unfold pick at ok
    rw [eq] at h
    exact (avoids_at (of_decide_eq_true ok).2 t h).elim
  exact (no_image img h).elim

theorem narrow {b : ℕ} (h : InChart b) (sh : Shield b) : On b := by
  obtain ⟨n,rfl,p⟩:=forced h sh
  rcases choice p with a|a|a
  · exact .inl (.inl ⟨n/16,by unfold A G;omega⟩)
  · exact .inl (.inr ⟨n/1024,by unfold D G;omega⟩)
  exact .inr ⟨n/32768,by unfold G ray;omega⟩

theorem actual {t : ℕ} (h : CheapSix (C t)) : Shield (G t) := by
  have leg : Row314RebookCompSix.LegacyH1 (G t) := by
    refine ⟨by unfold G;omega,b729_504,.of729_504,by decide +kernel,
      b729_504[8],List.getElem_mem ..,?_⟩
    change G t%11019960576=7621830226
    unfold G
    omega
  exact .seed (.seed (.inl leg))
    (.inr ⟨C t,h,⟨5682610,3359232⟩,b729_504,.b729_504,
      b729_504[8],List.getElem_mem ..,t,rfl,rfl⟩)

theorem first (n : ℕ) : Shield (A n) := by
  apply actual
  refine Or.inl ⟨by unfold C;omega,replace243_148,.breplace243_148,
    replace243_148[0],List.getElem_mem ..,445+729*n,?_⟩
  change C (5017+8192*n)=60762034+37748736*(445+729*n)
  unfold C
  omega

theorem second (n : ℕ) : Shield (D n) := by
  apply actual
  refine Or.inl ⟨by unfold C;omega,replace729_676,.breplace729_676,
    replace729_676[0],List.getElem_mem ..,492+729*n,?_⟩
  change C (355225+524288*n)=4656670642+2415919104*(492+729*n)
  unfold C
  omega

theorem classification (b : ℕ) : InChart b ∧ Shield b ↔ On b := by
  constructor
  · exact fun ⟨h,sh⟩ => narrow h sh
  rintro ((⟨n,rfl⟩|⟨n,rfl⟩)|⟨n,rfl⟩)
  · exact ⟨by unfold InChart A G;omega,first n⟩
  · exact ⟨by unfold InChart D G;omega,second n⟩
  exact ⟨by unfold InChart ray;omega,PowerThreadClass.real n⟩

theorem pairwise (j k : ℕ) : A j≠D k ∧ A j≠ray k ∧ D j≠ray k := by
  unfold A D G ray
  omega

theorem base {b : ℕ} (h : InChart b) : b%147456=82 ∧ b%71663616=33325138 := by
  unfold InChart at h
  omega

theorem clear {b : ℕ} (h : InChart b) : ¬Marked b :=
  PowerGate504Mask.unmarked Extra (base h).2

theorem stalled {b : ℕ} (h : InChart b) (extra : ℕ → Prop) :
    Row314FloorSourceJointFrontier.Stalled extra b ↔ On b := by
  have off : ¬Row314NestedSiblingRule.Mark extra b :=
    PowerGate504Mask.unmarked extra (base h).2
  constructor
  · rintro (⟨_,sh⟩|⟨m,_⟩)
    · exact narrow h sh
    exact (off m).elim
  exact fun a => .inl ⟨off,((classification b).mpr a).2⟩

theorem source {h : ℕ} (src : Source h) (c : InChart (parent h)) :
    On (parent h) :=
  (stalled c Extra).mp src.stalled

theorem other {b : ℕ} (h : InChart b) (no : ¬Left b) : Joined b := by
  by_cases sh : Shield b
  · obtain ⟨n,rfl⟩:=(narrow h sh).resolve_left no
    exact PowerThreadLine.connected _
  apply PowerThreadLine.by_old.mpr
  apply (Row314FundedBasin.supports_iff_path ..).mp
  intro P inv low
  have u:=(base h).1
  have own : Row314OwnTwoLift.OwnOne b := by
    unfold Row314OwnTwoLift.OwnOne
    constructor <;> omega
  exact Row314OwnerFloorDiscount.unmarked_unshielded (extra:=Extra)
    inv own sh (clear h) low

theorem residual {h : ℕ} (bad : Separated h) (c : InChart (parent h)) :
    Left (parent h) := by
  by_contra no
  exact bad.2 (other c no)

theorem chart_iff :
    (∀ b, InChart b → Joined b) ↔
      (∀ n, Joined (A n)) ∧ (∀ n, Joined (D n)) := by
  constructor
  · intro all
    exact ⟨fun n => all _ (by unfold InChart A G;omega),
      fun n => all _ (by unfold InChart D G;omega)⟩
  rintro ⟨a,d⟩ b h
  by_cases q : Left b
  · rcases q with ⟨n,rfl⟩|⟨n,rfl⟩
    · exact a n
    exact d n
  exact other h q


theorem left_iff (b : ℕ) :
    Left b ↔ b%90275517038592=55305784000594 ∨
      b%5777633090469888=3914584137400402 := by
  constructor
  · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact .inl (by unfold A G;omega)
    exact .inr (by unfold D G;omega)
  rintro (a|d)
  · exact .inl ⟨b/90275517038592,by unfold A G;omega⟩
  exact .inr ⟨b/5777633090469888,by unfold D G;omega⟩

theorem occupied {b : ℕ} (h : Left b) : b%1146617856=964952146 := by
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩
  · unfold A G
    omega
  unfold D G
  omega

theorem restored {b : ℕ} (h : InChart b) (no : b%1146617856≠964952146) :
    Joined b :=
  other h (fun q => no (occupied q))

/-- A cylinder 8192 times as wide as the original chart needs no new paths. -/
theorem extended {b : ℕ} (c : b%1146617856=391643218) : Joined b := by
  apply other (by unfold InChart;omega)
  rintro (⟨n,e⟩|⟨n,e⟩)
  · unfold A G at e
    omega
  unfold D G at e
  omega

theorem entire {b : ℕ} (c : b%1146617856=391643218)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P b → Q P b :=
  PowerThreadLine.by_rank.mp (extended c) P inv

theorem outside {h : ℕ} (bad : Separated h) :
    parent h%1146617856≠391643218 :=
  fun a => bad.2 (extended a)

#print axioms gates
#print axioms receipts
#print axioms tickets
#print axioms no_direct
#print axioms no_image
#print axioms no_transition
#print axioms parameter
#print axioms forced
#print axioms rule
#print axioms choice
#print axioms narrow
#print axioms actual
#print axioms first
#print axioms second
#print axioms classification
#print axioms pairwise
#print axioms base
#print axioms clear
#print axioms stalled
#print axioms source
#print axioms other
#print axioms residual
#print axioms chart_iff
#print axioms extended
#print axioms entire
#print axioms outside
#print axioms left_iff
#print axioms occupied
#print axioms restored
end CollatzConjecture.PowerGate504Demand
