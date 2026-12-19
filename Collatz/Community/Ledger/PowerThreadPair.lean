import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.PowerThreadMask
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open Row314CheckedSegments (Segment)
open ThreeHeightSixGateCertificates (Form value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CompFiveData
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000

/-- A common residue class containing every parent on the power-window ray. -/
def charts : List (ℕ × ℕ) := [(9393093476352,8481923924050)]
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

theorem no_use {i u b : ℕ} (address : b%9393093476352=8481923924050) :
    ¬Row314CompFiveGraph.Used i u b := by
  intro hit
  exact terminals safe hit (List.mem_singleton_self _) address

open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)

theorem unmarked {b : ℕ} (extra : ℕ → Prop)
    (address : b%9393093476352=8481923924050) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra b := by
  rintro ⟨_,h,_,_,_,⟨z,_,used,_⟩,_⟩
  exact no_use address used

#print axioms safe
#print axioms no_use
#print axioms unmarked
end CollatzConjecture.PowerThreadMask


/-!
# Two JointInterior gates for the entire depth-nine thread

At v = 10+512t the original section is divisible by 512.
Two literal Gate witnesses suffice. No price is assumed from
the arithmetic size alone, and no contact uses a long return.
-/
namespace CollatzConjecture.PowerThreadPair
open Function
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Source)
open Row314BatchRetainedShield (stock K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314FundedBasin (Path Covered of_meets)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits

set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 40000

variable {b c h q t x y j : ℕ}
def ray (v : ℕ) := 126768278387294290+184884258895036416*v
def upper (v : ℕ) := 11434924882485926+16677181699666569*v
def B (t : ℕ) := 1975610867337658450+94660740554258644992*t
def F (t : ℕ) := 523186038406131912190759474+25068285795528950566707265536*t
def G (t : ℕ) := 2092744153624527718793818930+100273143182115802266829062144*t
def Marked (b : ℕ) :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra b

theorem B0 (t : ℕ) :
    shortcutStep^[41] (B t)=761207313456454265+36472996377170786403*t := by
  have a : shortcutStep^[41] 1975610867337658450=761207313456454265 := by decide +kernel
  have s : shortcutSlope 41 1975610867337658450=3^25 := by decide +kernel
  rw [show B t=1975610867337658450+2^41*(43046721*t) by unfold B;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  norm_num
  omega

theorem B1 (t : ℕ) :
    shortcutStep^[41] (9*B t-1)=348060042732718+16677181699666569*t := by
  have a : shortcutStep^[41] 17780497806038926049=348060042732718 := by decide +kernel
  have s : shortcutSlope 41 17780497806038926049=3^16 := by decide +kernel
  rw [show 9*B t-1=17780497806038926049+2^41*(387420489*t) by unfold B;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  norm_num
  omega

theorem F0 (t : ℕ) :
    shortcutStep^[88] (F t)=253735771152151421+12157665459056928801*t := by
  have a : shortcutStep^[88] 523186038406131912190759474=253735771152151421 := by decide +kernel
  have s : shortcutSlope 88 523186038406131912190759474=3^36 := by decide +kernel
  rw [show F t=523186038406131912190759474+2^88*(81*t) by unfold F;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  norm_num
  omega

theorem F1 (t : ℕ) :
    shortcutStep^[88] (9*F t-1)=761207313456454265+36472996377170786403*t := by
  have a : shortcutStep^[88] 4708674345655187209716835265=761207313456454265 := by decide +kernel
  have s : shortcutSlope 88 4708674345655187209716835265=3^35 := by decide +kernel
  rw [show 9*F t-1=4708674345655187209716835265+2^88*(729*t) by unfold F;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  norm_num
  omega

theorem G0 (t : ℕ) :
    shortcutStep^[90] (G t)=348060042732718+16677181699666569*t := by
  have a : shortcutStep^[90] 2092744153624527718793818930=348060042732718 := by decide +kernel
  have s : shortcutSlope 90 2092744153624527718793818930=3^30 := by decide +kernel
  rw [show G t=2092744153624527718793818930+2^90*(81*t) by unfold G;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  norm_num
  omega

theorem G1 (t : ℕ) :
    shortcutStep^[90] (9*G t-1)=253735771152151421+12157665459056928801*t := by
  have a : shortcutStep^[90] 18834697382620749469144370369=253735771152151421 := by decide +kernel
  have s : shortcutSlope 90 18834697382620749469144370369=3^34 := by decide +kernel
  rw [show 9*G t-1=18834697382620749469144370369+2^90*(729*t) by unfold G;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  norm_num
  omega

open Row314JointInterior (Donors b41472_33508 b13824_10930)

theorem first (t : ℕ) : Donors (F t) := by
  refine ⟨_,.b41472_33508Path,_,List.mem_singleton_self _,?_⟩
  change F t%1207959552=2183959090%1207959552
  unfold F;omega

theorem second (t : ℕ) : Donors (G t) := by
  refine ⟨_,.b13824_10930Path,b13824_10930[5]'(by decide),List.getElem_mem ..,?_⟩
  change G t%154618822656=431490806578%154618822656
  unfold G;omega

theorem live (five : b%2304=2098) : ThreeRow224Price.Live b := by
  refine ⟨.inr (.inr ⟨b/288,by omega,?_⟩),.inr (by omega)⟩
  rintro (l|l|⟨g,w,e,_⟩)
  · norm_num at l;omega
  · norm_num at l;omega
  have a : 4^11 ∣ 4^(g+11)*w :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega : 11≤ g+11)) _
  obtain ⟨v,z⟩:=a
  norm_num at z
  omega

theorem floor (five : c%2304=2098) (lo : Donors c)
    (safe : c%9437184≠6010930) : stock c=c := by
  have good : ¬Row314OwnThreeFourFive.Raised c := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have low : Row314StratifiedPrice.Floor LowDonors c :=
    .inl (.inr (.inl lo))
  have keep : Keep c :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inl low)
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ _ = _
  rw [ThreeRow314Price.at_open314 (live five) (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.at_floor _ five good keep low, one_mul]

theorem price (off : ¬Marked b) (one : b%576=82)
    (five : c%2304=2098) (lo : Donors c) (safe : c%9437184≠6010930)
    (lim : c<2^30*b) : old c< old b := by
  classical
  have eq : old b=K*stock b := Row314CostlyTerminalLift.at_retained off
  have low:=oneLower b one
  have fine : stock c< stock b := by rw [floor five lo safe];exact lim.trans_le low
  rw [eq]
  exact lt_of_le_of_lt (Row314BatchMixedPrice.ceiling Extra _)
    (Nat.mul_lt_mul_of_pos_left fine (Nat.succ_pos _))

theorem costs (off : ¬Marked (B t)) : old (F t)< old (B t) ∧ old (G t)< old (B t) := by
  have one : B t%576=82 := by unfold B;omega
  exact ⟨price off one (by unfold F;omega) (first t) (by unfold F;omega)
      (by unfold F B;norm_num;omega),
    price off one (by unfold G;omega) (second t) (by unfold G;omega)
      (by unfold G B;norm_num;omega)⟩

theorem along {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem transfer (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (f : Q P (F t)) (g : Q P (G t)) : Q P (B t) := by
  have u : P (B t) ↔ P (9*F t-1) := by
    rw [along inv 41 (B t),along inv 88 (9*F t-1),B0,F1]
  have v : P (F t) ↔ P (9*G t-1) := by
    rw [along inv 88 (F t),along inv 90 (9*G t-1),F0,G1]
  have w : P (G t) ↔ P (9*B t-1) := by
    rw [along inv 90 (G t),along inv 41 (9*B t-1),G0,B1]
  exact u.trans (f.symm.trans (v.trans (g.symm.trans w)))

theorem literal (off : ¬Marked (B t)) :
    Row314CertifiedBudgetRank.Supports old (B t) (old (B t)) := by
  intro P inv below
  obtain ⟨f,g⟩:=costs off
  exact transfer t inv (below _ (by unfold F;omega) (by unfold F;omega) f)
    (below _ (by unfold G;omega) (by unfold G;omega) g)

theorem paid (off : ¬Marked (B t)) :
    Row314CertifiedBudgetRank.Supports previous (B t) (previous (B t)) :=
  fun P inv => (Row314PrepaidRank.step_iff inv _).mp (literal off P inv)

theorem rank_paid (off : ¬Marked (B t))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Below Row314ResidualBuyerRank.rank P (B t) → Q P (B t) :=
  (Row314CertifiedBudgetRank.step_iff (W:=previous) (M:=fun c => ¬Row314ResidualBuyerRank.Live c)
    inv _).mp (paid off P inv)

theorem to_ray (t : ℕ) : B t=ray (10+512*t) := by unfold B ray;omega

theorem mask (v : ℕ) : ray v%9393093476352=8481923924050 := by unfold ray;omega

theorem phase (v : ℕ) : 512 ∣ upper v ↔ v%512=10 := by
  rw [Nat.dvd_iff_mod_eq_zero,upper,Nat.add_mod, Nat.mul_mod 16677181699666569 v]
  norm_num
  omega

theorem upper_arm (v : ℕ) : shortcutStep^[32] (9*ray v-1)=upper v := by
  have a : shortcutStep^[32] 1140914505485648609=11434924882485926 := by decide +kernel
  have s : shortcutSlope 32 1140914505485648609=3^16 := by decide +kernel
  rw [show 9*ray v-1=1140914505485648609+2^32*(3^18*v) by unfold ray;norm_num;omega,
    shortcutIterate_add_pow,a,s]
  unfold upper
  norm_num
  omega

theorem coordinates {v : ℕ} (h : 512 ∣ upper v) : ∃ t, ray v=B t := by
  refine ⟨v/512,?_⟩
  rw [to_ray]
  have r:=(phase v).mp h
  congr 1
  omega

theorem halve (n : ℕ) : shortcutStep^[n] (2^n)=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply,pow_succ']
    have g : shortcutStep (2*2^n)=2^n := by
      have e : Even (2*2^n):=⟨2^n,by omega⟩
      rw [shortcutStep,ite_eq_left e]
      omega
    rw [g,ih]

theorem interval {n v : ℕ} (eq : 2^n=upper v) (size : 5000≤ n) :
    2^4096*(196609*1) ≤ previous (ray v) := by
  have b : 2^4096*(196609*1)≤(2:ℕ)^5000 := by decide +kernel
  have le : 2^5000≤2^n := Nat.pow_le_pow_right (by decide) size
  have floor : ray v≤ old (ray v) := Row314BatchMixedPrice.physical Extra (by unfold ray;omega)
  have h : upper v ≤ ray v := by unfold upper ray;omega
  exact b.trans (le.trans (eq.le.trans (h.trans (Row314PrepaidRank.physical floor))))

theorem remove_power {v n : ℕ} (eq : 2^n=upper v) (size : 5000≤ n)
    (off : ¬Marked (ray v)) (e : parent h=ray v) : ¬Source h := by
  have div : 512 ∣ upper v := by
    rw [←eq]
    exact Nat.pow_dvd_pow 2 (by omega : 9≤ n)
  obtain ⟨t,r⟩:=coordinates div
  have link : Path previous (previous (ray v)) (ray v) (9*ray v-1) := by
    rw [r] at off ⊢
    exact (Row314FundedBasin.supports_iff_path ..).mp (paid off)
  have last : Path previous (previous (ray v)) (9*ray v-1) 1 := by
    apply of_meets
    refine ⟨n+32,0,?_⟩
    rw [iterate_add_apply,upper_arm,←eq,halve]
    rfl
  intro src
  have g:=src.gap
  rw [e] at g
  exact Row314ExternalFrontier.gap_iff.mp g
    ⟨1,1,Relation.EqvGen.trans _ _ _ link last,last,Nat.one_pos,Nat.one_pos,
      by rw [max_self];exact interval eq size⟩

def binary : List ℕ → ℕ
  | [] => 0
  | d::l => binary l*2+d

def residue (M : ℕ) : List ℕ → ℕ
  | [] => 1%M
  | d::l => ((residue M l)^2*2^d)%M

theorem correct (M : ℕ) (l : List ℕ) :
    2^(binary l)%M=residue M l := by
  induction l with
  | nil => simp [residue,binary]
  | cons d l ih =>
    have a : 2^binary l ≡ residue M l [MOD M] := by
      change _%M=_%M
      rw [← ih, Nat.mod_mod]
    simp only [binary,residue,pow_add,pow_mul]
    exact (a.pow 2).mul (Nat.ModEq.refl _)

theorem cert {n a : ℕ} (l : List ℕ) (v : binary l=n) (w : residue 16677181699666569 l=a) :
    2^n%16677181699666569=a := by rw [← v,correct,w]

theorem seq_mod {a d u M : ℕ} (p : 1< M) (f : 2^a%M=u) (g : 2^d%M=1) (q : ℕ) :
    2^(a+d*q)%M=u := by
  have o : 2^d ≡ 1 [MOD M] := by
    change _%M=1%M
    rwa [Nat.mod_eq_of_lt p]
  have v := o.pow q
  rw [one_pow] at v
  rw [pow_add,pow_mul,show (2^a*(2^d)^q)%M=(2^a*1)%M from
      (Nat.ModEq.refl _).mul v, Nat.mul_one,f]

theorem exponent_residue (q : ℕ) :
    2^(4660752673333329+11118121133111046*q)%16677181699666569=11434924882485926 :=
  seq_mod (a:=4660752673333329) (d:=11118121133111046) (by decide)
    (cert [1,0,0,0,1,0,1,0,0,0,0,0,0,1,1,1,0,1,0,1,1,1,1,0,1,1,0,1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,1,0,0,0,0,1] (by decide +kernel) (by decide +kernel))
    (cert [0,1,1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,0,1,0,1,1,0,1,0,0,1,1,0,0,1,0,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,0,1,1,1,0,0,1] (by decide +kernel) (by decide +kernel)) q

theorem param {n : ℕ} (size : 5000≤ n)
    (res : 2^n%16677181699666569=11434924882485926) :
    ∃ v, 0< v ∧ 2^n=upper v := by
  let v:=2^n/16677181699666569
  have r : 2^n=upper v := by
    unfold upper
    rw [←res]
    exact (Nat.mod_add_div _ _).symm
  have p : 0< v := by
    by_contra! l
    have z : v=0:=by omega
    have w:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 55≤ n by omega)
    rw [z] at r
    unfold upper at r
    norm_num at r w
    omega
  exact ⟨v,p,r⟩

theorem free (v : ℕ) : ¬Marked (ray v) :=
  PowerThreadMask.unmarked Extra (mask v)

theorem entire {v : ℕ} (cut : 512 ∣ upper v)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Below Row314ResidualBuyerRank.rank P (ray v) → Q P (ray v) := by
  obtain ⟨t,e⟩:=coordinates cut
  have off:=free v
  rw [e] at off ⊢
  exact rank_paid off inv

theorem all_powers {n v : ℕ} (eq : 2^n=upper v) (size : 5000≤ n)
    (e : parent h=ray v) : ¬Source h :=
  remove_power eq size (free v) e

theorem window (q : ℕ) :
    ∃ v, 0< v ∧ 2^(4660752673333329+11118121133111046*q)=upper v ∧
      ∀ h, parent h=ray v → ¬Source h := by
  have l : 5000≤4660752673333329+11118121133111046*q := by omega
  obtain ⟨v,p,w⟩:=param l (exponent_residue q)
  exact ⟨v,p,w,fun _ e => all_powers w l e⟩

open Row314ResidualBuyerRank (rank Purchased)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)

def Cut (b : ℕ) := ∃ v, b=ray v ∧ v%512=10

def Remaining (P : ℕ → Prop) :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    ¬Cut (parent h) → Below rank P (parent h) → Q P (parent h)

theorem remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  constructor
  · intro f h a b c _
    exact f h a b c
  intro f h a b c
  by_cases hit : Cut (parent h)
  · obtain ⟨v,e,r⟩:=hit
    rw [e]
    exact entire ((phase v).mpr r) inv
  exact f h a b c hit

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining invariant)

#print axioms B0
#print axioms B1
#print axioms F0
#print axioms F1
#print axioms G0
#print axioms G1
#print axioms first
#print axioms second
#print axioms live
#print axioms floor
#print axioms price
#print axioms costs
#print axioms along
#print axioms transfer
#print axioms literal
#print axioms paid
#print axioms rank_paid
#print axioms to_ray
#print axioms mask
#print axioms phase
#print axioms upper_arm
#print axioms coordinates
#print axioms halve
#print axioms interval
#print axioms remove_power
#print axioms correct
#print axioms cert
#print axioms seq_mod
#print axioms exponent_residue
#print axioms param
#print axioms free
#print axioms entire
#print axioms all_powers
#print axioms window
#print axioms remaining
#print axioms open_steps_iff
end CollatzConjecture.PowerThreadPair
