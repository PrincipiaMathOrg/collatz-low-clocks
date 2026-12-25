import Collatz.Community.Ledger.Row314FamilyBNotTerminal
import Collatz.Community.Ledger.Row314InitialArmTransfer

/-!
# The seven initial-arm buyers are never `Discounted`

Part lean-bc1677aeb04e (asked by @jackrichardson).  For each chart `B(w) = B₀ + dB·w` of
`Row314InitialArmTransfer`, no compFive terminal (`Row314CompFiveGraph.Used`) equals `B(w)`: for
every primitive edge form `f` of all 621 compFive chunks, `B₀ mod gcd(f.slope, dB) ≠ f.constant mod
gcd(f.slope, dB)` (kernel-checked chunk by chunk).  Terminal values are primitive edge values
(`Row314FamilyBNotTerminal.terminal_primitive`), so `B(w)` is never `Row314CostedPointed.Discounted`
for any tariff data.  This discharges the explicit `¬Discounted` hypothesis of
`Row314InitialArmTransfer.crossed_old_chart_*`, `pay_old_chart_*` and `pay_rank_chart_*`.
-/

namespace CollatzConjecture.Row314InitialArmDiscounted

open Row314EnvelopeFootprintBatch (Node Header check forms)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open Row314CheckedSegments (Segment ofList append)
open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveData
open Row314FamilyBNotTerminal (miss terminal_primitive)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 32000

/-- The seven charts `(B₀, dB)`. -/
def charts : List (ℕ × ℕ) :=
  [(317627589394, 2484276475105963879170048),
   (23382741615058, 1617367496813778567168),
   (29407905059986, 12635683568857645056),
   (35149159178002, 15629716134964267083387673509888),
   (35433068504914, 25877879949020457074688),
   (47483395394770, 13249474533898474022240256),
   (81984381279634, 316501751733026408438600388575232)]

def formOK (f : Form) : Bool :=
  charts.all (fun p => p.1 % Nat.gcd f.slope p.2 != f.constant % Nat.gcd f.slope p.2)

def chunkOK (ns : List Node) : Bool := (forms ns).all formOK

def Clean (n : Node) : Prop :=
  ∀ e ∈ n.edges, e.prior = none → ∀ p ∈ charts, ∀ u w, value e.gate.form u ≠ p.1 + p.2 * w

theorem clean_of_chunkOK {ns : List Node} (ok : chunkOK ns = true) : ∀ n ∈ ns, Clean n := by
  intro n mem e emem prior p pmem u w
  have fmem : e.gate.form ∈ forms ns := by
    unfold forms
    refine List.mem_flatMap.mpr ⟨n, mem, ?_⟩
    unfold primitiveForms
    refine List.mem_filterMap.mpr ⟨e, emem, ?_⟩
    simp [primitiveForm, prior]
  have fok := List.all_eq_true.mp (List.all_eq_true.mp ok _ fmem) p pmem
  simp only [bne_iff_ne, ne_eq] at fok
  exact miss fok u w

def All {header : Header} {start count : ℕ} (seg : Segment header start count) : Prop :=
  ∀ k n, seg.get k = some n → Clean n

theorem allOf {header : Header} {start : ℕ} {ns : List Node}
    (ok : check header start ns = true) (good : chunkOK ns = true) : All (ofList ok) := by
  intro k n hit
  exact clean_of_chunkOK good n (List.mem_of_getElem? hit)

theorem allAppend {header : Header} {start a b : ℕ} {left : Segment header start a}
    {right : Segment header (start + a) b} (hl : All left) (hr : All right) :
    All (append left right) := by
  intro k n hit
  unfold append at hit
  dsimp only at hit
  split at hit
  · exact hl k n hit
  · exact hr (k - a) n hit

theorem good0 : chunkOK chunk0 = true := by decide +kernel
theorem good1 : chunkOK chunk1 = true := by decide +kernel
theorem good2 : chunkOK chunk2 = true := by decide +kernel
theorem good3 : chunkOK chunk3 = true := by decide +kernel
theorem good4 : chunkOK chunk4 = true := by decide +kernel
theorem good5 : chunkOK chunk5 = true := by decide +kernel
theorem good6 : chunkOK chunk6 = true := by decide +kernel
theorem good7 : chunkOK chunk7 = true := by decide +kernel
theorem good8 : chunkOK chunk8 = true := by decide +kernel
theorem good9 : chunkOK chunk9 = true := by decide +kernel
theorem good10 : chunkOK chunk10 = true := by decide +kernel
theorem good11 : chunkOK chunk11 = true := by decide +kernel
theorem good12 : chunkOK chunk12 = true := by decide +kernel
theorem good13 : chunkOK chunk13 = true := by decide +kernel
theorem good14 : chunkOK chunk14 = true := by decide +kernel
theorem good15 : chunkOK chunk15 = true := by decide +kernel
theorem good16 : chunkOK chunk16 = true := by decide +kernel
theorem good17 : chunkOK chunk17 = true := by decide +kernel
theorem good18 : chunkOK chunk18 = true := by decide +kernel
theorem good19 : chunkOK chunk19 = true := by decide +kernel
theorem good20 : chunkOK chunk20 = true := by decide +kernel
theorem good21 : chunkOK chunk21 = true := by decide +kernel
theorem good22 : chunkOK chunk22 = true := by decide +kernel
theorem good23 : chunkOK chunk23 = true := by decide +kernel
theorem good24 : chunkOK chunk24 = true := by decide +kernel
theorem good25 : chunkOK chunk25 = true := by decide +kernel
theorem good26 : chunkOK chunk26 = true := by decide +kernel
theorem good27 : chunkOK chunk27 = true := by decide +kernel
theorem good28 : chunkOK chunk28 = true := by decide +kernel
theorem good29 : chunkOK chunk29 = true := by decide +kernel
theorem good30 : chunkOK chunk30 = true := by decide +kernel
theorem good31 : chunkOK chunk31 = true := by decide +kernel
theorem good32 : chunkOK chunk32 = true := by decide +kernel
theorem good33 : chunkOK chunk33 = true := by decide +kernel
theorem good34 : chunkOK chunk34 = true := by decide +kernel
theorem good35 : chunkOK chunk35 = true := by decide +kernel
theorem good36 : chunkOK chunk36 = true := by decide +kernel
theorem good37 : chunkOK chunk37 = true := by decide +kernel
theorem good38 : chunkOK chunk38 = true := by decide +kernel
theorem good39 : chunkOK chunk39 = true := by decide +kernel
theorem good40 : chunkOK chunk40 = true := by decide +kernel
theorem good41 : chunkOK chunk41 = true := by decide +kernel
theorem good42 : chunkOK chunk42 = true := by decide +kernel
theorem good43 : chunkOK chunk43 = true := by decide +kernel
theorem good44 : chunkOK chunk44 = true := by decide +kernel
theorem good45 : chunkOK chunk45 = true := by decide +kernel
theorem good46 : chunkOK chunk46 = true := by decide +kernel
theorem good47 : chunkOK chunk47 = true := by decide +kernel
theorem good48 : chunkOK chunk48 = true := by decide +kernel
theorem good49 : chunkOK chunk49 = true := by decide +kernel
theorem good50 : chunkOK chunk50 = true := by decide +kernel
theorem good51 : chunkOK chunk51 = true := by decide +kernel
theorem good52 : chunkOK chunk52 = true := by decide +kernel
theorem good53 : chunkOK chunk53 = true := by decide +kernel
theorem good54 : chunkOK chunk54 = true := by decide +kernel
theorem good55 : chunkOK chunk55 = true := by decide +kernel
theorem good56 : chunkOK chunk56 = true := by decide +kernel
theorem good57 : chunkOK chunk57 = true := by decide +kernel
theorem good58 : chunkOK chunk58 = true := by decide +kernel
theorem good59 : chunkOK chunk59 = true := by decide +kernel
theorem good60 : chunkOK chunk60 = true := by decide +kernel
theorem good61 : chunkOK chunk61 = true := by decide +kernel
theorem good62 : chunkOK chunk62 = true := by decide +kernel
theorem good63 : chunkOK chunk63 = true := by decide +kernel
theorem good64 : chunkOK chunk64 = true := by decide +kernel
theorem good65 : chunkOK chunk65 = true := by decide +kernel
theorem good66 : chunkOK chunk66 = true := by decide +kernel
theorem good67 : chunkOK chunk67 = true := by decide +kernel
theorem good68 : chunkOK chunk68 = true := by decide +kernel
theorem good69 : chunkOK chunk69 = true := by decide +kernel
theorem good70 : chunkOK chunk70 = true := by decide +kernel
theorem good71 : chunkOK chunk71 = true := by decide +kernel
theorem good72 : chunkOK chunk72 = true := by decide +kernel
theorem good73 : chunkOK chunk73 = true := by decide +kernel
theorem good74 : chunkOK chunk74 = true := by decide +kernel
theorem good75 : chunkOK chunk75 = true := by decide +kernel
theorem good76 : chunkOK chunk76 = true := by decide +kernel
theorem good77 : chunkOK chunk77 = true := by decide +kernel
theorem good78 : chunkOK chunk78 = true := by decide +kernel
theorem good79 : chunkOK chunk79 = true := by decide +kernel
theorem good80 : chunkOK chunk80 = true := by decide +kernel
theorem good81 : chunkOK chunk81 = true := by decide +kernel
theorem good82 : chunkOK chunk82 = true := by decide +kernel
theorem good83 : chunkOK chunk83 = true := by decide +kernel
theorem good84 : chunkOK chunk84 = true := by decide +kernel
theorem good85 : chunkOK chunk85 = true := by decide +kernel
theorem good86 : chunkOK chunk86 = true := by decide +kernel
theorem good87 : chunkOK chunk87 = true := by decide +kernel
theorem good88 : chunkOK chunk88 = true := by decide +kernel
theorem good89 : chunkOK chunk89 = true := by decide +kernel
theorem good90 : chunkOK chunk90 = true := by decide +kernel
theorem good91 : chunkOK chunk91 = true := by decide +kernel
theorem good92 : chunkOK chunk92 = true := by decide +kernel
theorem good93 : chunkOK chunk93 = true := by decide +kernel
theorem good94 : chunkOK chunk94 = true := by decide +kernel
theorem good95 : chunkOK chunk95 = true := by decide +kernel
theorem good96 : chunkOK chunk96 = true := by decide +kernel
theorem good97 : chunkOK chunk97 = true := by decide +kernel
theorem good98 : chunkOK chunk98 = true := by decide +kernel
theorem good99 : chunkOK chunk99 = true := by decide +kernel
theorem good100 : chunkOK chunk100 = true := by decide +kernel
theorem good101 : chunkOK chunk101 = true := by decide +kernel
theorem good102 : chunkOK chunk102 = true := by decide +kernel
theorem good103 : chunkOK chunk103 = true := by decide +kernel
theorem good104 : chunkOK chunk104 = true := by decide +kernel
theorem good105 : chunkOK chunk105 = true := by decide +kernel
theorem good106 : chunkOK chunk106 = true := by decide +kernel
theorem good107 : chunkOK chunk107 = true := by decide +kernel
theorem good108 : chunkOK chunk108 = true := by decide +kernel
theorem good109 : chunkOK chunk109 = true := by decide +kernel
theorem good110 : chunkOK chunk110 = true := by decide +kernel
theorem good111 : chunkOK chunk111 = true := by decide +kernel
theorem good112 : chunkOK chunk112 = true := by decide +kernel
theorem good113 : chunkOK chunk113 = true := by decide +kernel
theorem good114 : chunkOK chunk114 = true := by decide +kernel
theorem good115 : chunkOK chunk115 = true := by decide +kernel
theorem good116 : chunkOK chunk116 = true := by decide +kernel
theorem good117 : chunkOK chunk117 = true := by decide +kernel
theorem good118 : chunkOK chunk118 = true := by decide +kernel
theorem good119 : chunkOK chunk119 = true := by decide +kernel
theorem good120 : chunkOK chunk120 = true := by decide +kernel
theorem good121 : chunkOK chunk121 = true := by decide +kernel
theorem good122 : chunkOK chunk122 = true := by decide +kernel
theorem good123 : chunkOK chunk123 = true := by decide +kernel
theorem good124 : chunkOK chunk124 = true := by decide +kernel
theorem good125 : chunkOK chunk125 = true := by decide +kernel
theorem good126 : chunkOK chunk126 = true := by decide +kernel
theorem good127 : chunkOK chunk127 = true := by decide +kernel
theorem good128 : chunkOK chunk128 = true := by decide +kernel
theorem good129 : chunkOK chunk129 = true := by decide +kernel
theorem good130 : chunkOK chunk130 = true := by decide +kernel
theorem good131 : chunkOK chunk131 = true := by decide +kernel
theorem good132 : chunkOK chunk132 = true := by decide +kernel
theorem good133 : chunkOK chunk133 = true := by decide +kernel
theorem good134 : chunkOK chunk134 = true := by decide +kernel
theorem good135 : chunkOK chunk135 = true := by decide +kernel
theorem good136 : chunkOK chunk136 = true := by decide +kernel
theorem good137 : chunkOK chunk137 = true := by decide +kernel
theorem good138 : chunkOK chunk138 = true := by decide +kernel
theorem good139 : chunkOK chunk139 = true := by decide +kernel
theorem good140 : chunkOK chunk140 = true := by decide +kernel
theorem good141 : chunkOK chunk141 = true := by decide +kernel
theorem good142 : chunkOK chunk142 = true := by decide +kernel
theorem good143 : chunkOK chunk143 = true := by decide +kernel
theorem good144 : chunkOK chunk144 = true := by decide +kernel
theorem good145 : chunkOK chunk145 = true := by decide +kernel
theorem good146 : chunkOK chunk146 = true := by decide +kernel
theorem good147 : chunkOK chunk147 = true := by decide +kernel
theorem good148 : chunkOK chunk148 = true := by decide +kernel
theorem good149 : chunkOK chunk149 = true := by decide +kernel
theorem good150 : chunkOK chunk150 = true := by decide +kernel
theorem good151 : chunkOK chunk151 = true := by decide +kernel
theorem good152 : chunkOK chunk152 = true := by decide +kernel
theorem good153 : chunkOK chunk153 = true := by decide +kernel
theorem good154 : chunkOK chunk154 = true := by decide +kernel
theorem good155 : chunkOK chunk155 = true := by decide +kernel
theorem good156 : chunkOK chunk156 = true := by decide +kernel
theorem good157 : chunkOK chunk157 = true := by decide +kernel
theorem good158 : chunkOK chunk158 = true := by decide +kernel
theorem good159 : chunkOK chunk159 = true := by decide +kernel
theorem good160 : chunkOK chunk160 = true := by decide +kernel
theorem good161 : chunkOK chunk161 = true := by decide +kernel
theorem good162 : chunkOK chunk162 = true := by decide +kernel
theorem good163 : chunkOK chunk163 = true := by decide +kernel
theorem good164 : chunkOK chunk164 = true := by decide +kernel
theorem good165 : chunkOK chunk165 = true := by decide +kernel
theorem good166 : chunkOK chunk166 = true := by decide +kernel
theorem good167 : chunkOK chunk167 = true := by decide +kernel
theorem good168 : chunkOK chunk168 = true := by decide +kernel
theorem good169 : chunkOK chunk169 = true := by decide +kernel
theorem good170 : chunkOK chunk170 = true := by decide +kernel
theorem good171 : chunkOK chunk171 = true := by decide +kernel
theorem good172 : chunkOK chunk172 = true := by decide +kernel
theorem good173 : chunkOK chunk173 = true := by decide +kernel
theorem good174 : chunkOK chunk174 = true := by decide +kernel
theorem good175 : chunkOK chunk175 = true := by decide +kernel
theorem good176 : chunkOK chunk176 = true := by decide +kernel
theorem good177 : chunkOK chunk177 = true := by decide +kernel
theorem good178 : chunkOK chunk178 = true := by decide +kernel
theorem good179 : chunkOK chunk179 = true := by decide +kernel
theorem good180 : chunkOK chunk180 = true := by decide +kernel
theorem good181 : chunkOK chunk181 = true := by decide +kernel
theorem good182 : chunkOK chunk182 = true := by decide +kernel
theorem good183 : chunkOK chunk183 = true := by decide +kernel
theorem good184 : chunkOK chunk184 = true := by decide +kernel
theorem good185 : chunkOK chunk185 = true := by decide +kernel
theorem good186 : chunkOK chunk186 = true := by decide +kernel
theorem good187 : chunkOK chunk187 = true := by decide +kernel
theorem good188 : chunkOK chunk188 = true := by decide +kernel
theorem good189 : chunkOK chunk189 = true := by decide +kernel
theorem good190 : chunkOK chunk190 = true := by decide +kernel
theorem good191 : chunkOK chunk191 = true := by decide +kernel
theorem good192 : chunkOK chunk192 = true := by decide +kernel
theorem good193 : chunkOK chunk193 = true := by decide +kernel
theorem good194 : chunkOK chunk194 = true := by decide +kernel
theorem good195 : chunkOK chunk195 = true := by decide +kernel
theorem good196 : chunkOK chunk196 = true := by decide +kernel
theorem good197 : chunkOK chunk197 = true := by decide +kernel
theorem good198 : chunkOK chunk198 = true := by decide +kernel
theorem good199 : chunkOK chunk199 = true := by decide +kernel
theorem good200 : chunkOK chunk200 = true := by decide +kernel
theorem good201 : chunkOK chunk201 = true := by decide +kernel
theorem good202 : chunkOK chunk202 = true := by decide +kernel
theorem good203 : chunkOK chunk203 = true := by decide +kernel
theorem good204 : chunkOK chunk204 = true := by decide +kernel
theorem good205 : chunkOK chunk205 = true := by decide +kernel
theorem good206 : chunkOK chunk206 = true := by decide +kernel
theorem good207 : chunkOK chunk207 = true := by decide +kernel
theorem good208 : chunkOK chunk208 = true := by decide +kernel
theorem good209 : chunkOK chunk209 = true := by decide +kernel
theorem good210 : chunkOK chunk210 = true := by decide +kernel
theorem good211 : chunkOK chunk211 = true := by decide +kernel
theorem good212 : chunkOK chunk212 = true := by decide +kernel
theorem good213 : chunkOK chunk213 = true := by decide +kernel
theorem good214 : chunkOK chunk214 = true := by decide +kernel
theorem good215 : chunkOK chunk215 = true := by decide +kernel
theorem good216 : chunkOK chunk216 = true := by decide +kernel
theorem good217 : chunkOK chunk217 = true := by decide +kernel
theorem good218 : chunkOK chunk218 = true := by decide +kernel
theorem good219 : chunkOK chunk219 = true := by decide +kernel
theorem good220 : chunkOK chunk220 = true := by decide +kernel
theorem good221 : chunkOK chunk221 = true := by decide +kernel
theorem good222 : chunkOK chunk222 = true := by decide +kernel
theorem good223 : chunkOK chunk223 = true := by decide +kernel
theorem good224 : chunkOK chunk224 = true := by decide +kernel
theorem good225 : chunkOK chunk225 = true := by decide +kernel
theorem good226 : chunkOK chunk226 = true := by decide +kernel
theorem good227 : chunkOK chunk227 = true := by decide +kernel
theorem good228 : chunkOK chunk228 = true := by decide +kernel
theorem good229 : chunkOK chunk229 = true := by decide +kernel
theorem good230 : chunkOK chunk230 = true := by decide +kernel
theorem good231 : chunkOK chunk231 = true := by decide +kernel
theorem good232 : chunkOK chunk232 = true := by decide +kernel
theorem good233 : chunkOK chunk233 = true := by decide +kernel
theorem good234 : chunkOK chunk234 = true := by decide +kernel
theorem good235 : chunkOK chunk235 = true := by decide +kernel
theorem good236 : chunkOK chunk236 = true := by decide +kernel
theorem good237 : chunkOK chunk237 = true := by decide +kernel
theorem good238 : chunkOK chunk238 = true := by decide +kernel
theorem good239 : chunkOK chunk239 = true := by decide +kernel
theorem good240 : chunkOK chunk240 = true := by decide +kernel
theorem good241 : chunkOK chunk241 = true := by decide +kernel
theorem good242 : chunkOK chunk242 = true := by decide +kernel
theorem good243 : chunkOK chunk243 = true := by decide +kernel
theorem good244 : chunkOK chunk244 = true := by decide +kernel
theorem good245 : chunkOK chunk245 = true := by decide +kernel
theorem good246 : chunkOK chunk246 = true := by decide +kernel
theorem good247 : chunkOK chunk247 = true := by decide +kernel
theorem good248 : chunkOK chunk248 = true := by decide +kernel
theorem good249 : chunkOK chunk249 = true := by decide +kernel
theorem good250 : chunkOK chunk250 = true := by decide +kernel
theorem good251 : chunkOK chunk251 = true := by decide +kernel
theorem good252 : chunkOK chunk252 = true := by decide +kernel
theorem good253 : chunkOK chunk253 = true := by decide +kernel
theorem good254 : chunkOK chunk254 = true := by decide +kernel
theorem good255 : chunkOK chunk255 = true := by decide +kernel
theorem good256 : chunkOK chunk256 = true := by decide +kernel
theorem good257 : chunkOK chunk257 = true := by decide +kernel
theorem good258 : chunkOK chunk258 = true := by decide +kernel
theorem good259 : chunkOK chunk259 = true := by decide +kernel
theorem good260 : chunkOK chunk260 = true := by decide +kernel
theorem good261 : chunkOK chunk261 = true := by decide +kernel
theorem good262 : chunkOK chunk262 = true := by decide +kernel
theorem good263 : chunkOK chunk263 = true := by decide +kernel
theorem good264 : chunkOK chunk264 = true := by decide +kernel
theorem good265 : chunkOK chunk265 = true := by decide +kernel
theorem good266 : chunkOK chunk266 = true := by decide +kernel
theorem good267 : chunkOK chunk267 = true := by decide +kernel
theorem good268 : chunkOK chunk268 = true := by decide +kernel
theorem good269 : chunkOK chunk269 = true := by decide +kernel
theorem good270 : chunkOK chunk270 = true := by decide +kernel
theorem good271 : chunkOK chunk271 = true := by decide +kernel
theorem good272 : chunkOK chunk272 = true := by decide +kernel
theorem good273 : chunkOK chunk273 = true := by decide +kernel
theorem good274 : chunkOK chunk274 = true := by decide +kernel
theorem good275 : chunkOK chunk275 = true := by decide +kernel
theorem good276 : chunkOK chunk276 = true := by decide +kernel
theorem good277 : chunkOK chunk277 = true := by decide +kernel
theorem good278 : chunkOK chunk278 = true := by decide +kernel
theorem good279 : chunkOK chunk279 = true := by decide +kernel
theorem good280 : chunkOK chunk280 = true := by decide +kernel
theorem good281 : chunkOK chunk281 = true := by decide +kernel
theorem good282 : chunkOK chunk282 = true := by decide +kernel
theorem good283 : chunkOK chunk283 = true := by decide +kernel
theorem good284 : chunkOK chunk284 = true := by decide +kernel
theorem good285 : chunkOK chunk285 = true := by decide +kernel
theorem good286 : chunkOK chunk286 = true := by decide +kernel
theorem good287 : chunkOK chunk287 = true := by decide +kernel
theorem good288 : chunkOK chunk288 = true := by decide +kernel
theorem good289 : chunkOK chunk289 = true := by decide +kernel
theorem good290 : chunkOK chunk290 = true := by decide +kernel
theorem good291 : chunkOK chunk291 = true := by decide +kernel
theorem good292 : chunkOK chunk292 = true := by decide +kernel
theorem good293 : chunkOK chunk293 = true := by decide +kernel
theorem good294 : chunkOK chunk294 = true := by decide +kernel
theorem good295 : chunkOK chunk295 = true := by decide +kernel
theorem good296 : chunkOK chunk296 = true := by decide +kernel
theorem good297 : chunkOK chunk297 = true := by decide +kernel
theorem good298 : chunkOK chunk298 = true := by decide +kernel
theorem good299 : chunkOK chunk299 = true := by decide +kernel
theorem good300 : chunkOK chunk300 = true := by decide +kernel
theorem good301 : chunkOK chunk301 = true := by decide +kernel
theorem good302 : chunkOK chunk302 = true := by decide +kernel
theorem good303 : chunkOK chunk303 = true := by decide +kernel
theorem good304 : chunkOK chunk304 = true := by decide +kernel
theorem good305 : chunkOK chunk305 = true := by decide +kernel
theorem good306 : chunkOK chunk306 = true := by decide +kernel
theorem good307 : chunkOK chunk307 = true := by decide +kernel
theorem good308 : chunkOK chunk308 = true := by decide +kernel
theorem good309 : chunkOK chunk309 = true := by decide +kernel
theorem good310 : chunkOK chunk310 = true := by decide +kernel
theorem good311 : chunkOK chunk311 = true := by decide +kernel
theorem good312 : chunkOK chunk312 = true := by decide +kernel
theorem good313 : chunkOK chunk313 = true := by decide +kernel
theorem good314 : chunkOK chunk314 = true := by decide +kernel
theorem good315 : chunkOK chunk315 = true := by decide +kernel
theorem good316 : chunkOK chunk316 = true := by decide +kernel
theorem good317 : chunkOK chunk317 = true := by decide +kernel
theorem good318 : chunkOK chunk318 = true := by decide +kernel
theorem good319 : chunkOK chunk319 = true := by decide +kernel
theorem good320 : chunkOK chunk320 = true := by decide +kernel
theorem good321 : chunkOK chunk321 = true := by decide +kernel
theorem good322 : chunkOK chunk322 = true := by decide +kernel
theorem good323 : chunkOK chunk323 = true := by decide +kernel
theorem good324 : chunkOK chunk324 = true := by decide +kernel
theorem good325 : chunkOK chunk325 = true := by decide +kernel
theorem good326 : chunkOK chunk326 = true := by decide +kernel
theorem good327 : chunkOK chunk327 = true := by decide +kernel
theorem good328 : chunkOK chunk328 = true := by decide +kernel
theorem good329 : chunkOK chunk329 = true := by decide +kernel
theorem good330 : chunkOK chunk330 = true := by decide +kernel
theorem good331 : chunkOK chunk331 = true := by decide +kernel
theorem good332 : chunkOK chunk332 = true := by decide +kernel
theorem good333 : chunkOK chunk333 = true := by decide +kernel
theorem good334 : chunkOK chunk334 = true := by decide +kernel
theorem good335 : chunkOK chunk335 = true := by decide +kernel
theorem good336 : chunkOK chunk336 = true := by decide +kernel
theorem good337 : chunkOK chunk337 = true := by decide +kernel
theorem good338 : chunkOK chunk338 = true := by decide +kernel
theorem good339 : chunkOK chunk339 = true := by decide +kernel
theorem good340 : chunkOK chunk340 = true := by decide +kernel
theorem good341 : chunkOK chunk341 = true := by decide +kernel
theorem good342 : chunkOK chunk342 = true := by decide +kernel
theorem good343 : chunkOK chunk343 = true := by decide +kernel
theorem good344 : chunkOK chunk344 = true := by decide +kernel
theorem good345 : chunkOK chunk345 = true := by decide +kernel
theorem good346 : chunkOK chunk346 = true := by decide +kernel
theorem good347 : chunkOK chunk347 = true := by decide +kernel
theorem good348 : chunkOK chunk348 = true := by decide +kernel
theorem good349 : chunkOK chunk349 = true := by decide +kernel
theorem good350 : chunkOK chunk350 = true := by decide +kernel
theorem good351 : chunkOK chunk351 = true := by decide +kernel
theorem good352 : chunkOK chunk352 = true := by decide +kernel
theorem good353 : chunkOK chunk353 = true := by decide +kernel
theorem good354 : chunkOK chunk354 = true := by decide +kernel
theorem good355 : chunkOK chunk355 = true := by decide +kernel
theorem good356 : chunkOK chunk356 = true := by decide +kernel
theorem good357 : chunkOK chunk357 = true := by decide +kernel
theorem good358 : chunkOK chunk358 = true := by decide +kernel
theorem good359 : chunkOK chunk359 = true := by decide +kernel
theorem good360 : chunkOK chunk360 = true := by decide +kernel
theorem good361 : chunkOK chunk361 = true := by decide +kernel
theorem good362 : chunkOK chunk362 = true := by decide +kernel
theorem good363 : chunkOK chunk363 = true := by decide +kernel
theorem good364 : chunkOK chunk364 = true := by decide +kernel
theorem good365 : chunkOK chunk365 = true := by decide +kernel
theorem good366 : chunkOK chunk366 = true := by decide +kernel
theorem good367 : chunkOK chunk367 = true := by decide +kernel
theorem good368 : chunkOK chunk368 = true := by decide +kernel
theorem good369 : chunkOK chunk369 = true := by decide +kernel
theorem good370 : chunkOK chunk370 = true := by decide +kernel
theorem good371 : chunkOK chunk371 = true := by decide +kernel
theorem good372 : chunkOK chunk372 = true := by decide +kernel
theorem good373 : chunkOK chunk373 = true := by decide +kernel
theorem good374 : chunkOK chunk374 = true := by decide +kernel
theorem good375 : chunkOK chunk375 = true := by decide +kernel
theorem good376 : chunkOK chunk376 = true := by decide +kernel
theorem good377 : chunkOK chunk377 = true := by decide +kernel
theorem good378 : chunkOK chunk378 = true := by decide +kernel
theorem good379 : chunkOK chunk379 = true := by decide +kernel
theorem good380 : chunkOK chunk380 = true := by decide +kernel
theorem good381 : chunkOK chunk381 = true := by decide +kernel
theorem good382 : chunkOK chunk382 = true := by decide +kernel
theorem good383 : chunkOK chunk383 = true := by decide +kernel
theorem good384 : chunkOK chunk384 = true := by decide +kernel
theorem good385 : chunkOK chunk385 = true := by decide +kernel
theorem good386 : chunkOK chunk386 = true := by decide +kernel
theorem good387 : chunkOK chunk387 = true := by decide +kernel
theorem good388 : chunkOK chunk388 = true := by decide +kernel
theorem good389 : chunkOK chunk389 = true := by decide +kernel
theorem good390 : chunkOK chunk390 = true := by decide +kernel
theorem good391 : chunkOK chunk391 = true := by decide +kernel
theorem good392 : chunkOK chunk392 = true := by decide +kernel
theorem good393 : chunkOK chunk393 = true := by decide +kernel
theorem good394 : chunkOK chunk394 = true := by decide +kernel
theorem good395 : chunkOK chunk395 = true := by decide +kernel
theorem good396 : chunkOK chunk396 = true := by decide +kernel
theorem good397 : chunkOK chunk397 = true := by decide +kernel
theorem good398 : chunkOK chunk398 = true := by decide +kernel
theorem good399 : chunkOK chunk399 = true := by decide +kernel
theorem good400 : chunkOK chunk400 = true := by decide +kernel
theorem good401 : chunkOK chunk401 = true := by decide +kernel
theorem good402 : chunkOK chunk402 = true := by decide +kernel
theorem good403 : chunkOK chunk403 = true := by decide +kernel
theorem good404 : chunkOK chunk404 = true := by decide +kernel
theorem good405 : chunkOK chunk405 = true := by decide +kernel
theorem good406 : chunkOK chunk406 = true := by decide +kernel
theorem good407 : chunkOK chunk407 = true := by decide +kernel
theorem good408 : chunkOK chunk408 = true := by decide +kernel
theorem good409 : chunkOK chunk409 = true := by decide +kernel
theorem good410 : chunkOK chunk410 = true := by decide +kernel
theorem good411 : chunkOK chunk411 = true := by decide +kernel
theorem good412 : chunkOK chunk412 = true := by decide +kernel
theorem good413 : chunkOK chunk413 = true := by decide +kernel
theorem good414 : chunkOK chunk414 = true := by decide +kernel
theorem good415 : chunkOK chunk415 = true := by decide +kernel
theorem good416 : chunkOK chunk416 = true := by decide +kernel
theorem good417 : chunkOK chunk417 = true := by decide +kernel
theorem good418 : chunkOK chunk418 = true := by decide +kernel
theorem good419 : chunkOK chunk419 = true := by decide +kernel
theorem good420 : chunkOK chunk420 = true := by decide +kernel
theorem good421 : chunkOK chunk421 = true := by decide +kernel
theorem good422 : chunkOK chunk422 = true := by decide +kernel
theorem good423 : chunkOK chunk423 = true := by decide +kernel
theorem good424 : chunkOK chunk424 = true := by decide +kernel
theorem good425 : chunkOK chunk425 = true := by decide +kernel
theorem good426 : chunkOK chunk426 = true := by decide +kernel
theorem good427 : chunkOK chunk427 = true := by decide +kernel
theorem good428 : chunkOK chunk428 = true := by decide +kernel
theorem good429 : chunkOK chunk429 = true := by decide +kernel
theorem good430 : chunkOK chunk430 = true := by decide +kernel
theorem good431 : chunkOK chunk431 = true := by decide +kernel
theorem good432 : chunkOK chunk432 = true := by decide +kernel
theorem good433 : chunkOK chunk433 = true := by decide +kernel
theorem good434 : chunkOK chunk434 = true := by decide +kernel
theorem good435 : chunkOK chunk435 = true := by decide +kernel
theorem good436 : chunkOK chunk436 = true := by decide +kernel
theorem good437 : chunkOK chunk437 = true := by decide +kernel
theorem good438 : chunkOK chunk438 = true := by decide +kernel
theorem good439 : chunkOK chunk439 = true := by decide +kernel
theorem good440 : chunkOK chunk440 = true := by decide +kernel
theorem good441 : chunkOK chunk441 = true := by decide +kernel
theorem good442 : chunkOK chunk442 = true := by decide +kernel
theorem good443 : chunkOK chunk443 = true := by decide +kernel
theorem good444 : chunkOK chunk444 = true := by decide +kernel
theorem good445 : chunkOK chunk445 = true := by decide +kernel
theorem good446 : chunkOK chunk446 = true := by decide +kernel
theorem good447 : chunkOK chunk447 = true := by decide +kernel
theorem good448 : chunkOK chunk448 = true := by decide +kernel
theorem good449 : chunkOK chunk449 = true := by decide +kernel
theorem good450 : chunkOK chunk450 = true := by decide +kernel
theorem good451 : chunkOK chunk451 = true := by decide +kernel
theorem good452 : chunkOK chunk452 = true := by decide +kernel
theorem good453 : chunkOK chunk453 = true := by decide +kernel
theorem good454 : chunkOK chunk454 = true := by decide +kernel
theorem good455 : chunkOK chunk455 = true := by decide +kernel
theorem good456 : chunkOK chunk456 = true := by decide +kernel
theorem good457 : chunkOK chunk457 = true := by decide +kernel
theorem good458 : chunkOK chunk458 = true := by decide +kernel
theorem good459 : chunkOK chunk459 = true := by decide +kernel
theorem good460 : chunkOK chunk460 = true := by decide +kernel
theorem good461 : chunkOK chunk461 = true := by decide +kernel
theorem good462 : chunkOK chunk462 = true := by decide +kernel
theorem good463 : chunkOK chunk463 = true := by decide +kernel
theorem good464 : chunkOK chunk464 = true := by decide +kernel
theorem good465 : chunkOK chunk465 = true := by decide +kernel
theorem good466 : chunkOK chunk466 = true := by decide +kernel
theorem good467 : chunkOK chunk467 = true := by decide +kernel
theorem good468 : chunkOK chunk468 = true := by decide +kernel
theorem good469 : chunkOK chunk469 = true := by decide +kernel
theorem good470 : chunkOK chunk470 = true := by decide +kernel
theorem good471 : chunkOK chunk471 = true := by decide +kernel
theorem good472 : chunkOK chunk472 = true := by decide +kernel
theorem good473 : chunkOK chunk473 = true := by decide +kernel
theorem good474 : chunkOK chunk474 = true := by decide +kernel
theorem good475 : chunkOK chunk475 = true := by decide +kernel
theorem good476 : chunkOK chunk476 = true := by decide +kernel
theorem good477 : chunkOK chunk477 = true := by decide +kernel
theorem good478 : chunkOK chunk478 = true := by decide +kernel
theorem good479 : chunkOK chunk479 = true := by decide +kernel
theorem good480 : chunkOK chunk480 = true := by decide +kernel
theorem good481 : chunkOK chunk481 = true := by decide +kernel
theorem good482 : chunkOK chunk482 = true := by decide +kernel
theorem good483 : chunkOK chunk483 = true := by decide +kernel
theorem good484 : chunkOK chunk484 = true := by decide +kernel
theorem good485 : chunkOK chunk485 = true := by decide +kernel
theorem good486 : chunkOK chunk486 = true := by decide +kernel
theorem good487 : chunkOK chunk487 = true := by decide +kernel
theorem good488 : chunkOK chunk488 = true := by decide +kernel
theorem good489 : chunkOK chunk489 = true := by decide +kernel
theorem good490 : chunkOK chunk490 = true := by decide +kernel
theorem good491 : chunkOK chunk491 = true := by decide +kernel
theorem good492 : chunkOK chunk492 = true := by decide +kernel
theorem good493 : chunkOK chunk493 = true := by decide +kernel
theorem good494 : chunkOK chunk494 = true := by decide +kernel
theorem good495 : chunkOK chunk495 = true := by decide +kernel
theorem good496 : chunkOK chunk496 = true := by decide +kernel
theorem good497 : chunkOK chunk497 = true := by decide +kernel
theorem good498 : chunkOK chunk498 = true := by decide +kernel
theorem good499 : chunkOK chunk499 = true := by decide +kernel
theorem good500 : chunkOK chunk500 = true := by decide +kernel
theorem good501 : chunkOK chunk501 = true := by decide +kernel
theorem good502 : chunkOK chunk502 = true := by decide +kernel
theorem good503 : chunkOK chunk503 = true := by decide +kernel
theorem good504 : chunkOK chunk504 = true := by decide +kernel
theorem good505 : chunkOK chunk505 = true := by decide +kernel
theorem good506 : chunkOK chunk506 = true := by decide +kernel
theorem good507 : chunkOK chunk507 = true := by decide +kernel
theorem good508 : chunkOK chunk508 = true := by decide +kernel
theorem good509 : chunkOK chunk509 = true := by decide +kernel
theorem good510 : chunkOK chunk510 = true := by decide +kernel
theorem good511 : chunkOK chunk511 = true := by decide +kernel
theorem good512 : chunkOK chunk512 = true := by decide +kernel
theorem good513 : chunkOK chunk513 = true := by decide +kernel
theorem good514 : chunkOK chunk514 = true := by decide +kernel
theorem good515 : chunkOK chunk515 = true := by decide +kernel
theorem good516 : chunkOK chunk516 = true := by decide +kernel
theorem good517 : chunkOK chunk517 = true := by decide +kernel
theorem good518 : chunkOK chunk518 = true := by decide +kernel
theorem good519 : chunkOK chunk519 = true := by decide +kernel
theorem good520 : chunkOK chunk520 = true := by decide +kernel
theorem good521 : chunkOK chunk521 = true := by decide +kernel
theorem good522 : chunkOK chunk522 = true := by decide +kernel
theorem good523 : chunkOK chunk523 = true := by decide +kernel
theorem good524 : chunkOK chunk524 = true := by decide +kernel
theorem good525 : chunkOK chunk525 = true := by decide +kernel
theorem good526 : chunkOK chunk526 = true := by decide +kernel
theorem good527 : chunkOK chunk527 = true := by decide +kernel
theorem good528 : chunkOK chunk528 = true := by decide +kernel
theorem good529 : chunkOK chunk529 = true := by decide +kernel
theorem good530 : chunkOK chunk530 = true := by decide +kernel
theorem good531 : chunkOK chunk531 = true := by decide +kernel
theorem good532 : chunkOK chunk532 = true := by decide +kernel
theorem good533 : chunkOK chunk533 = true := by decide +kernel
theorem good534 : chunkOK chunk534 = true := by decide +kernel
theorem good535 : chunkOK chunk535 = true := by decide +kernel
theorem good536 : chunkOK chunk536 = true := by decide +kernel
theorem good537 : chunkOK chunk537 = true := by decide +kernel
theorem good538 : chunkOK chunk538 = true := by decide +kernel
theorem good539 : chunkOK chunk539 = true := by decide +kernel
theorem good540 : chunkOK chunk540 = true := by decide +kernel
theorem good541 : chunkOK chunk541 = true := by decide +kernel
theorem good542 : chunkOK chunk542 = true := by decide +kernel
theorem good543 : chunkOK chunk543 = true := by decide +kernel
theorem good544 : chunkOK chunk544 = true := by decide +kernel
theorem good545 : chunkOK chunk545 = true := by decide +kernel
theorem good546 : chunkOK chunk546 = true := by decide +kernel
theorem good547 : chunkOK chunk547 = true := by decide +kernel
theorem good548 : chunkOK chunk548 = true := by decide +kernel
theorem good549 : chunkOK chunk549 = true := by decide +kernel
theorem good550 : chunkOK chunk550 = true := by decide +kernel
theorem good551 : chunkOK chunk551 = true := by decide +kernel
theorem good552 : chunkOK chunk552 = true := by decide +kernel
theorem good553 : chunkOK chunk553 = true := by decide +kernel
theorem good554 : chunkOK chunk554 = true := by decide +kernel
theorem good555 : chunkOK chunk555 = true := by decide +kernel
theorem good556 : chunkOK chunk556 = true := by decide +kernel
theorem good557 : chunkOK chunk557 = true := by decide +kernel
theorem good558 : chunkOK chunk558 = true := by decide +kernel
theorem good559 : chunkOK chunk559 = true := by decide +kernel
theorem good560 : chunkOK chunk560 = true := by decide +kernel
theorem good561 : chunkOK chunk561 = true := by decide +kernel
theorem good562 : chunkOK chunk562 = true := by decide +kernel
theorem good563 : chunkOK chunk563 = true := by decide +kernel
theorem good564 : chunkOK chunk564 = true := by decide +kernel
theorem good565 : chunkOK chunk565 = true := by decide +kernel
theorem good566 : chunkOK chunk566 = true := by decide +kernel
theorem good567 : chunkOK chunk567 = true := by decide +kernel
theorem good568 : chunkOK chunk568 = true := by decide +kernel
theorem good569 : chunkOK chunk569 = true := by decide +kernel
theorem good570 : chunkOK chunk570 = true := by decide +kernel
theorem good571 : chunkOK chunk571 = true := by decide +kernel
theorem good572 : chunkOK chunk572 = true := by decide +kernel
theorem good573 : chunkOK chunk573 = true := by decide +kernel
theorem good574 : chunkOK chunk574 = true := by decide +kernel
theorem good575 : chunkOK chunk575 = true := by decide +kernel
theorem good576 : chunkOK chunk576 = true := by decide +kernel
theorem good577 : chunkOK chunk577 = true := by decide +kernel
theorem good578 : chunkOK chunk578 = true := by decide +kernel
theorem good579 : chunkOK chunk579 = true := by decide +kernel
theorem good580 : chunkOK chunk580 = true := by decide +kernel
theorem good581 : chunkOK chunk581 = true := by decide +kernel
theorem good582 : chunkOK chunk582 = true := by decide +kernel
theorem good583 : chunkOK chunk583 = true := by decide +kernel
theorem good584 : chunkOK chunk584 = true := by decide +kernel
theorem good585 : chunkOK chunk585 = true := by decide +kernel
theorem good586 : chunkOK chunk586 = true := by decide +kernel
theorem good587 : chunkOK chunk587 = true := by decide +kernel
theorem good588 : chunkOK chunk588 = true := by decide +kernel
theorem good589 : chunkOK chunk589 = true := by decide +kernel
theorem good590 : chunkOK chunk590 = true := by decide +kernel
theorem good591 : chunkOK chunk591 = true := by decide +kernel
theorem good592 : chunkOK chunk592 = true := by decide +kernel
theorem good593 : chunkOK chunk593 = true := by decide +kernel
theorem good594 : chunkOK chunk594 = true := by decide +kernel
theorem good595 : chunkOK chunk595 = true := by decide +kernel
theorem good596 : chunkOK chunk596 = true := by decide +kernel
theorem good597 : chunkOK chunk597 = true := by decide +kernel
theorem good598 : chunkOK chunk598 = true := by decide +kernel
theorem good599 : chunkOK chunk599 = true := by decide +kernel
theorem good600 : chunkOK chunk600 = true := by decide +kernel
theorem good601 : chunkOK chunk601 = true := by decide +kernel
theorem good602 : chunkOK chunk602 = true := by decide +kernel
theorem good603 : chunkOK chunk603 = true := by decide +kernel
theorem good604 : chunkOK chunk604 = true := by decide +kernel
theorem good605 : chunkOK chunk605 = true := by decide +kernel
theorem good606 : chunkOK chunk606 = true := by decide +kernel
theorem good607 : chunkOK chunk607 = true := by decide +kernel
theorem good608 : chunkOK chunk608 = true := by decide +kernel
theorem good609 : chunkOK chunk609 = true := by decide +kernel
theorem good610 : chunkOK chunk610 = true := by decide +kernel
theorem good611 : chunkOK chunk611 = true := by decide +kernel
theorem good612 : chunkOK chunk612 = true := by decide +kernel
theorem good613 : chunkOK chunk613 = true := by decide +kernel
theorem good614 : chunkOK chunk614 = true := by decide +kernel
theorem good615 : chunkOK chunk615 = true := by decide +kernel
theorem good616 : chunkOK chunk616 = true := by decide +kernel
theorem good617 : chunkOK chunk617 = true := by decide +kernel
theorem good618 : chunkOK chunk618 = true := by decide +kernel
theorem good619 : chunkOK chunk619 = true := by decide +kernel
theorem good620 : chunkOK chunk620 = true := by decide +kernel

theorem all_part0 : All Row314CompFiveGraph.part0 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid0 good0) (allAppend (allOf valid1 good1) (allOf valid2 good2))) (allAppend (allOf valid3 good3) (allAppend (allOf valid4 good4) (allOf valid5 good5)))) (allAppend (allAppend (allOf valid6 good6) (allAppend (allOf valid7 good7) (allOf valid8 good8))) (allAppend (allOf valid9 good9) (allAppend (allOf valid10 good10) (allOf valid11 good11))))) (allAppend (allAppend (allAppend (allOf valid12 good12) (allAppend (allOf valid13 good13) (allOf valid14 good14))) (allAppend (allOf valid15 good15) (allAppend (allOf valid16 good16) (allOf valid17 good17)))) (allAppend (allAppend (allOf valid18 good18) (allAppend (allOf valid19 good19) (allOf valid20 good20))) (allAppend (allOf valid21 good21) (allAppend (allOf valid22 good22) (allOf valid23 good23))))))

theorem all_part1 : All Row314CompFiveGraph.part1 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid24 good24) (allAppend (allOf valid25 good25) (allOf valid26 good26))) (allAppend (allOf valid27 good27) (allAppend (allOf valid28 good28) (allOf valid29 good29)))) (allAppend (allAppend (allOf valid30 good30) (allAppend (allOf valid31 good31) (allOf valid32 good32))) (allAppend (allOf valid33 good33) (allAppend (allOf valid34 good34) (allOf valid35 good35))))) (allAppend (allAppend (allAppend (allOf valid36 good36) (allAppend (allOf valid37 good37) (allOf valid38 good38))) (allAppend (allOf valid39 good39) (allAppend (allOf valid40 good40) (allOf valid41 good41)))) (allAppend (allAppend (allOf valid42 good42) (allAppend (allOf valid43 good43) (allOf valid44 good44))) (allAppend (allOf valid45 good45) (allAppend (allOf valid46 good46) (allOf valid47 good47))))))

theorem all_part2 : All Row314CompFiveGraph.part2 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid48 good48) (allAppend (allOf valid49 good49) (allOf valid50 good50))) (allAppend (allOf valid51 good51) (allAppend (allOf valid52 good52) (allOf valid53 good53)))) (allAppend (allAppend (allOf valid54 good54) (allAppend (allOf valid55 good55) (allOf valid56 good56))) (allAppend (allOf valid57 good57) (allAppend (allOf valid58 good58) (allOf valid59 good59))))) (allAppend (allAppend (allAppend (allOf valid60 good60) (allAppend (allOf valid61 good61) (allOf valid62 good62))) (allAppend (allOf valid63 good63) (allAppend (allOf valid64 good64) (allOf valid65 good65)))) (allAppend (allAppend (allOf valid66 good66) (allAppend (allOf valid67 good67) (allOf valid68 good68))) (allAppend (allOf valid69 good69) (allAppend (allOf valid70 good70) (allOf valid71 good71))))))

theorem all_part3 : All Row314CompFiveGraph.part3 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid72 good72) (allAppend (allOf valid73 good73) (allOf valid74 good74))) (allAppend (allOf valid75 good75) (allAppend (allOf valid76 good76) (allOf valid77 good77)))) (allAppend (allAppend (allOf valid78 good78) (allAppend (allOf valid79 good79) (allOf valid80 good80))) (allAppend (allOf valid81 good81) (allAppend (allOf valid82 good82) (allOf valid83 good83))))) (allAppend (allAppend (allAppend (allOf valid84 good84) (allAppend (allOf valid85 good85) (allOf valid86 good86))) (allAppend (allOf valid87 good87) (allAppend (allOf valid88 good88) (allOf valid89 good89)))) (allAppend (allAppend (allOf valid90 good90) (allAppend (allOf valid91 good91) (allOf valid92 good92))) (allAppend (allOf valid93 good93) (allAppend (allOf valid94 good94) (allOf valid95 good95))))))

theorem all_part4 : All Row314CompFiveGraph.part4 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid96 good96) (allAppend (allOf valid97 good97) (allOf valid98 good98))) (allAppend (allOf valid99 good99) (allAppend (allOf valid100 good100) (allOf valid101 good101)))) (allAppend (allAppend (allOf valid102 good102) (allAppend (allOf valid103 good103) (allOf valid104 good104))) (allAppend (allOf valid105 good105) (allAppend (allOf valid106 good106) (allOf valid107 good107))))) (allAppend (allAppend (allAppend (allOf valid108 good108) (allAppend (allOf valid109 good109) (allOf valid110 good110))) (allAppend (allOf valid111 good111) (allAppend (allOf valid112 good112) (allOf valid113 good113)))) (allAppend (allAppend (allOf valid114 good114) (allAppend (allOf valid115 good115) (allOf valid116 good116))) (allAppend (allOf valid117 good117) (allAppend (allOf valid118 good118) (allOf valid119 good119))))))

theorem all_part5 : All Row314CompFiveGraph.part5 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid120 good120) (allAppend (allOf valid121 good121) (allOf valid122 good122))) (allAppend (allOf valid123 good123) (allAppend (allOf valid124 good124) (allOf valid125 good125)))) (allAppend (allAppend (allOf valid126 good126) (allAppend (allOf valid127 good127) (allOf valid128 good128))) (allAppend (allOf valid129 good129) (allAppend (allOf valid130 good130) (allOf valid131 good131))))) (allAppend (allAppend (allAppend (allOf valid132 good132) (allAppend (allOf valid133 good133) (allOf valid134 good134))) (allAppend (allOf valid135 good135) (allAppend (allOf valid136 good136) (allOf valid137 good137)))) (allAppend (allAppend (allOf valid138 good138) (allAppend (allOf valid139 good139) (allOf valid140 good140))) (allAppend (allOf valid141 good141) (allAppend (allOf valid142 good142) (allOf valid143 good143))))))

theorem all_part6 : All Row314CompFiveGraph.part6 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid144 good144) (allAppend (allOf valid145 good145) (allOf valid146 good146))) (allAppend (allOf valid147 good147) (allAppend (allOf valid148 good148) (allOf valid149 good149)))) (allAppend (allAppend (allOf valid150 good150) (allAppend (allOf valid151 good151) (allOf valid152 good152))) (allAppend (allOf valid153 good153) (allAppend (allOf valid154 good154) (allOf valid155 good155))))) (allAppend (allAppend (allAppend (allOf valid156 good156) (allAppend (allOf valid157 good157) (allOf valid158 good158))) (allAppend (allOf valid159 good159) (allAppend (allOf valid160 good160) (allOf valid161 good161)))) (allAppend (allAppend (allOf valid162 good162) (allAppend (allOf valid163 good163) (allOf valid164 good164))) (allAppend (allOf valid165 good165) (allAppend (allOf valid166 good166) (allOf valid167 good167))))))

theorem all_part7 : All Row314CompFiveGraph.part7 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid168 good168) (allAppend (allOf valid169 good169) (allOf valid170 good170))) (allAppend (allOf valid171 good171) (allAppend (allOf valid172 good172) (allOf valid173 good173)))) (allAppend (allAppend (allOf valid174 good174) (allAppend (allOf valid175 good175) (allOf valid176 good176))) (allAppend (allOf valid177 good177) (allAppend (allOf valid178 good178) (allOf valid179 good179))))) (allAppend (allAppend (allAppend (allOf valid180 good180) (allAppend (allOf valid181 good181) (allOf valid182 good182))) (allAppend (allOf valid183 good183) (allAppend (allOf valid184 good184) (allOf valid185 good185)))) (allAppend (allAppend (allOf valid186 good186) (allAppend (allOf valid187 good187) (allOf valid188 good188))) (allAppend (allOf valid189 good189) (allAppend (allOf valid190 good190) (allOf valid191 good191))))))

theorem all_part8 : All Row314CompFiveGraph.part8 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid192 good192) (allAppend (allOf valid193 good193) (allOf valid194 good194))) (allAppend (allOf valid195 good195) (allAppend (allOf valid196 good196) (allOf valid197 good197)))) (allAppend (allAppend (allOf valid198 good198) (allAppend (allOf valid199 good199) (allOf valid200 good200))) (allAppend (allOf valid201 good201) (allAppend (allOf valid202 good202) (allOf valid203 good203))))) (allAppend (allAppend (allAppend (allOf valid204 good204) (allAppend (allOf valid205 good205) (allOf valid206 good206))) (allAppend (allOf valid207 good207) (allAppend (allOf valid208 good208) (allOf valid209 good209)))) (allAppend (allAppend (allOf valid210 good210) (allAppend (allOf valid211 good211) (allOf valid212 good212))) (allAppend (allOf valid213 good213) (allAppend (allOf valid214 good214) (allOf valid215 good215))))))

theorem all_part9 : All Row314CompFiveGraph.part9 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid216 good216) (allAppend (allOf valid217 good217) (allOf valid218 good218))) (allAppend (allOf valid219 good219) (allAppend (allOf valid220 good220) (allOf valid221 good221)))) (allAppend (allAppend (allOf valid222 good222) (allAppend (allOf valid223 good223) (allOf valid224 good224))) (allAppend (allOf valid225 good225) (allAppend (allOf valid226 good226) (allOf valid227 good227))))) (allAppend (allAppend (allAppend (allOf valid228 good228) (allAppend (allOf valid229 good229) (allOf valid230 good230))) (allAppend (allOf valid231 good231) (allAppend (allOf valid232 good232) (allOf valid233 good233)))) (allAppend (allAppend (allOf valid234 good234) (allAppend (allOf valid235 good235) (allOf valid236 good236))) (allAppend (allOf valid237 good237) (allAppend (allOf valid238 good238) (allOf valid239 good239))))))

theorem all_part10 : All Row314CompFiveGraph.part10 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid240 good240) (allAppend (allOf valid241 good241) (allOf valid242 good242))) (allAppend (allOf valid243 good243) (allAppend (allOf valid244 good244) (allOf valid245 good245)))) (allAppend (allAppend (allOf valid246 good246) (allAppend (allOf valid247 good247) (allOf valid248 good248))) (allAppend (allOf valid249 good249) (allAppend (allOf valid250 good250) (allOf valid251 good251))))) (allAppend (allAppend (allAppend (allOf valid252 good252) (allAppend (allOf valid253 good253) (allOf valid254 good254))) (allAppend (allOf valid255 good255) (allAppend (allOf valid256 good256) (allOf valid257 good257)))) (allAppend (allAppend (allOf valid258 good258) (allAppend (allOf valid259 good259) (allOf valid260 good260))) (allAppend (allOf valid261 good261) (allAppend (allOf valid262 good262) (allOf valid263 good263))))))

theorem all_part11 : All Row314CompFiveGraph.part11 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid264 good264) (allAppend (allOf valid265 good265) (allOf valid266 good266))) (allAppend (allOf valid267 good267) (allAppend (allOf valid268 good268) (allOf valid269 good269)))) (allAppend (allAppend (allOf valid270 good270) (allAppend (allOf valid271 good271) (allOf valid272 good272))) (allAppend (allOf valid273 good273) (allAppend (allOf valid274 good274) (allOf valid275 good275))))) (allAppend (allAppend (allAppend (allOf valid276 good276) (allAppend (allOf valid277 good277) (allOf valid278 good278))) (allAppend (allOf valid279 good279) (allAppend (allOf valid280 good280) (allOf valid281 good281)))) (allAppend (allAppend (allOf valid282 good282) (allAppend (allOf valid283 good283) (allOf valid284 good284))) (allAppend (allOf valid285 good285) (allAppend (allOf valid286 good286) (allOf valid287 good287))))))

theorem all_part12 : All Row314CompFiveGraph.part12 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid288 good288) (allAppend (allOf valid289 good289) (allOf valid290 good290))) (allAppend (allOf valid291 good291) (allAppend (allOf valid292 good292) (allOf valid293 good293)))) (allAppend (allAppend (allOf valid294 good294) (allAppend (allOf valid295 good295) (allOf valid296 good296))) (allAppend (allOf valid297 good297) (allAppend (allOf valid298 good298) (allOf valid299 good299))))) (allAppend (allAppend (allAppend (allOf valid300 good300) (allAppend (allOf valid301 good301) (allOf valid302 good302))) (allAppend (allOf valid303 good303) (allAppend (allOf valid304 good304) (allOf valid305 good305)))) (allAppend (allAppend (allOf valid306 good306) (allAppend (allOf valid307 good307) (allOf valid308 good308))) (allAppend (allOf valid309 good309) (allAppend (allOf valid310 good310) (allOf valid311 good311))))))

theorem all_part13 : All Row314CompFiveGraph.part13 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid312 good312) (allAppend (allOf valid313 good313) (allOf valid314 good314))) (allAppend (allOf valid315 good315) (allAppend (allOf valid316 good316) (allOf valid317 good317)))) (allAppend (allAppend (allOf valid318 good318) (allAppend (allOf valid319 good319) (allOf valid320 good320))) (allAppend (allOf valid321 good321) (allAppend (allOf valid322 good322) (allOf valid323 good323))))) (allAppend (allAppend (allAppend (allOf valid324 good324) (allAppend (allOf valid325 good325) (allOf valid326 good326))) (allAppend (allOf valid327 good327) (allAppend (allOf valid328 good328) (allOf valid329 good329)))) (allAppend (allAppend (allOf valid330 good330) (allAppend (allOf valid331 good331) (allOf valid332 good332))) (allAppend (allOf valid333 good333) (allAppend (allOf valid334 good334) (allOf valid335 good335))))))

theorem all_part14 : All Row314CompFiveGraph.part14 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid336 good336) (allAppend (allOf valid337 good337) (allOf valid338 good338))) (allAppend (allOf valid339 good339) (allAppend (allOf valid340 good340) (allOf valid341 good341)))) (allAppend (allAppend (allOf valid342 good342) (allAppend (allOf valid343 good343) (allOf valid344 good344))) (allAppend (allOf valid345 good345) (allAppend (allOf valid346 good346) (allOf valid347 good347))))) (allAppend (allAppend (allAppend (allOf valid348 good348) (allAppend (allOf valid349 good349) (allOf valid350 good350))) (allAppend (allOf valid351 good351) (allAppend (allOf valid352 good352) (allOf valid353 good353)))) (allAppend (allAppend (allOf valid354 good354) (allAppend (allOf valid355 good355) (allOf valid356 good356))) (allAppend (allOf valid357 good357) (allAppend (allOf valid358 good358) (allOf valid359 good359))))))

theorem all_part15 : All Row314CompFiveGraph.part15 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid360 good360) (allAppend (allOf valid361 good361) (allOf valid362 good362))) (allAppend (allOf valid363 good363) (allAppend (allOf valid364 good364) (allOf valid365 good365)))) (allAppend (allAppend (allOf valid366 good366) (allAppend (allOf valid367 good367) (allOf valid368 good368))) (allAppend (allOf valid369 good369) (allAppend (allOf valid370 good370) (allOf valid371 good371))))) (allAppend (allAppend (allAppend (allOf valid372 good372) (allAppend (allOf valid373 good373) (allOf valid374 good374))) (allAppend (allOf valid375 good375) (allAppend (allOf valid376 good376) (allOf valid377 good377)))) (allAppend (allAppend (allOf valid378 good378) (allAppend (allOf valid379 good379) (allOf valid380 good380))) (allAppend (allOf valid381 good381) (allAppend (allOf valid382 good382) (allOf valid383 good383))))))

theorem all_part16 : All Row314CompFiveGraph.part16 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid384 good384) (allAppend (allOf valid385 good385) (allOf valid386 good386))) (allAppend (allOf valid387 good387) (allAppend (allOf valid388 good388) (allOf valid389 good389)))) (allAppend (allAppend (allOf valid390 good390) (allAppend (allOf valid391 good391) (allOf valid392 good392))) (allAppend (allOf valid393 good393) (allAppend (allOf valid394 good394) (allOf valid395 good395))))) (allAppend (allAppend (allAppend (allOf valid396 good396) (allAppend (allOf valid397 good397) (allOf valid398 good398))) (allAppend (allOf valid399 good399) (allAppend (allOf valid400 good400) (allOf valid401 good401)))) (allAppend (allAppend (allOf valid402 good402) (allAppend (allOf valid403 good403) (allOf valid404 good404))) (allAppend (allOf valid405 good405) (allAppend (allOf valid406 good406) (allOf valid407 good407))))))

theorem all_part17 : All Row314CompFiveGraph.part17 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid408 good408) (allAppend (allOf valid409 good409) (allOf valid410 good410))) (allAppend (allOf valid411 good411) (allAppend (allOf valid412 good412) (allOf valid413 good413)))) (allAppend (allAppend (allOf valid414 good414) (allAppend (allOf valid415 good415) (allOf valid416 good416))) (allAppend (allOf valid417 good417) (allAppend (allOf valid418 good418) (allOf valid419 good419))))) (allAppend (allAppend (allAppend (allOf valid420 good420) (allAppend (allOf valid421 good421) (allOf valid422 good422))) (allAppend (allOf valid423 good423) (allAppend (allOf valid424 good424) (allOf valid425 good425)))) (allAppend (allAppend (allOf valid426 good426) (allAppend (allOf valid427 good427) (allOf valid428 good428))) (allAppend (allOf valid429 good429) (allAppend (allOf valid430 good430) (allOf valid431 good431))))))

theorem all_part18 : All Row314CompFiveGraph.part18 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid432 good432) (allAppend (allOf valid433 good433) (allOf valid434 good434))) (allAppend (allOf valid435 good435) (allAppend (allOf valid436 good436) (allOf valid437 good437)))) (allAppend (allAppend (allOf valid438 good438) (allAppend (allOf valid439 good439) (allOf valid440 good440))) (allAppend (allOf valid441 good441) (allAppend (allOf valid442 good442) (allOf valid443 good443))))) (allAppend (allAppend (allAppend (allOf valid444 good444) (allAppend (allOf valid445 good445) (allOf valid446 good446))) (allAppend (allOf valid447 good447) (allAppend (allOf valid448 good448) (allOf valid449 good449)))) (allAppend (allAppend (allOf valid450 good450) (allAppend (allOf valid451 good451) (allOf valid452 good452))) (allAppend (allOf valid453 good453) (allAppend (allOf valid454 good454) (allOf valid455 good455))))))

theorem all_part19 : All Row314CompFiveGraph.part19 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid456 good456) (allAppend (allOf valid457 good457) (allOf valid458 good458))) (allAppend (allOf valid459 good459) (allAppend (allOf valid460 good460) (allOf valid461 good461)))) (allAppend (allAppend (allOf valid462 good462) (allAppend (allOf valid463 good463) (allOf valid464 good464))) (allAppend (allOf valid465 good465) (allAppend (allOf valid466 good466) (allOf valid467 good467))))) (allAppend (allAppend (allAppend (allOf valid468 good468) (allAppend (allOf valid469 good469) (allOf valid470 good470))) (allAppend (allOf valid471 good471) (allAppend (allOf valid472 good472) (allOf valid473 good473)))) (allAppend (allAppend (allOf valid474 good474) (allAppend (allOf valid475 good475) (allOf valid476 good476))) (allAppend (allOf valid477 good477) (allAppend (allOf valid478 good478) (allOf valid479 good479))))))

theorem all_part20 : All Row314CompFiveGraph.part20 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid480 good480) (allAppend (allOf valid481 good481) (allOf valid482 good482))) (allAppend (allOf valid483 good483) (allAppend (allOf valid484 good484) (allOf valid485 good485)))) (allAppend (allAppend (allOf valid486 good486) (allAppend (allOf valid487 good487) (allOf valid488 good488))) (allAppend (allOf valid489 good489) (allAppend (allOf valid490 good490) (allOf valid491 good491))))) (allAppend (allAppend (allAppend (allOf valid492 good492) (allAppend (allOf valid493 good493) (allOf valid494 good494))) (allAppend (allOf valid495 good495) (allAppend (allOf valid496 good496) (allOf valid497 good497)))) (allAppend (allAppend (allOf valid498 good498) (allAppend (allOf valid499 good499) (allOf valid500 good500))) (allAppend (allOf valid501 good501) (allAppend (allOf valid502 good502) (allOf valid503 good503))))))

theorem all_part21 : All Row314CompFiveGraph.part21 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid504 good504) (allAppend (allOf valid505 good505) (allOf valid506 good506))) (allAppend (allOf valid507 good507) (allAppend (allOf valid508 good508) (allOf valid509 good509)))) (allAppend (allAppend (allOf valid510 good510) (allAppend (allOf valid511 good511) (allOf valid512 good512))) (allAppend (allOf valid513 good513) (allAppend (allOf valid514 good514) (allOf valid515 good515))))) (allAppend (allAppend (allAppend (allOf valid516 good516) (allAppend (allOf valid517 good517) (allOf valid518 good518))) (allAppend (allOf valid519 good519) (allAppend (allOf valid520 good520) (allOf valid521 good521)))) (allAppend (allAppend (allOf valid522 good522) (allAppend (allOf valid523 good523) (allOf valid524 good524))) (allAppend (allOf valid525 good525) (allAppend (allOf valid526 good526) (allOf valid527 good527))))))

theorem all_part22 : All Row314CompFiveGraph.part22 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid528 good528) (allAppend (allOf valid529 good529) (allOf valid530 good530))) (allAppend (allOf valid531 good531) (allAppend (allOf valid532 good532) (allOf valid533 good533)))) (allAppend (allAppend (allOf valid534 good534) (allAppend (allOf valid535 good535) (allOf valid536 good536))) (allAppend (allOf valid537 good537) (allAppend (allOf valid538 good538) (allOf valid539 good539))))) (allAppend (allAppend (allAppend (allOf valid540 good540) (allAppend (allOf valid541 good541) (allOf valid542 good542))) (allAppend (allOf valid543 good543) (allAppend (allOf valid544 good544) (allOf valid545 good545)))) (allAppend (allAppend (allOf valid546 good546) (allAppend (allOf valid547 good547) (allOf valid548 good548))) (allAppend (allOf valid549 good549) (allAppend (allOf valid550 good550) (allOf valid551 good551))))))

theorem all_part23 : All Row314CompFiveGraph.part23 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid552 good552) (allAppend (allOf valid553 good553) (allOf valid554 good554))) (allAppend (allOf valid555 good555) (allAppend (allOf valid556 good556) (allOf valid557 good557)))) (allAppend (allAppend (allOf valid558 good558) (allAppend (allOf valid559 good559) (allOf valid560 good560))) (allAppend (allOf valid561 good561) (allAppend (allOf valid562 good562) (allOf valid563 good563))))) (allAppend (allAppend (allAppend (allOf valid564 good564) (allAppend (allOf valid565 good565) (allOf valid566 good566))) (allAppend (allOf valid567 good567) (allAppend (allOf valid568 good568) (allOf valid569 good569)))) (allAppend (allAppend (allOf valid570 good570) (allAppend (allOf valid571 good571) (allOf valid572 good572))) (allAppend (allOf valid573 good573) (allAppend (allOf valid574 good574) (allOf valid575 good575))))))

theorem all_part24 : All Row314CompFiveGraph.part24 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid576 good576) (allAppend (allOf valid577 good577) (allOf valid578 good578))) (allAppend (allOf valid579 good579) (allAppend (allOf valid580 good580) (allOf valid581 good581)))) (allAppend (allAppend (allOf valid582 good582) (allAppend (allOf valid583 good583) (allOf valid584 good584))) (allAppend (allOf valid585 good585) (allAppend (allOf valid586 good586) (allOf valid587 good587))))) (allAppend (allAppend (allAppend (allOf valid588 good588) (allAppend (allOf valid589 good589) (allOf valid590 good590))) (allAppend (allOf valid591 good591) (allAppend (allOf valid592 good592) (allOf valid593 good593)))) (allAppend (allAppend (allOf valid594 good594) (allAppend (allOf valid595 good595) (allOf valid596 good596))) (allAppend (allOf valid597 good597) (allAppend (allOf valid598 good598) (allOf valid599 good599))))))

theorem all_part25 : All Row314CompFiveGraph.part25 :=
  (allAppend (allAppend (allAppend (allAppend (allOf valid600 good600) (allOf valid601 good601)) (allAppend (allOf valid602 good602) (allAppend (allOf valid603 good603) (allOf valid604 good604)))) (allAppend (allAppend (allOf valid605 good605) (allOf valid606 good606)) (allAppend (allOf valid607 good607) (allAppend (allOf valid608 good608) (allOf valid609 good609))))) (allAppend (allAppend (allAppend (allOf valid610 good610) (allOf valid611 good611)) (allAppend (allOf valid612 good612) (allAppend (allOf valid613 good613) (allOf valid614 good614)))) (allAppend (allAppend (allOf valid615 good615) (allAppend (allOf valid616 good616) (allOf valid617 good617))) (allAppend (allOf valid618 good618) (allAppend (allOf valid619 good619) (allOf valid620 good620))))))

theorem all_book : All Row314CompFiveGraph.book :=
  (allAppend (allAppend (allAppend (allAppend all_part0 (allAppend all_part1 all_part2)) (allAppend all_part3 (allAppend all_part4 all_part5))) (allAppend (allAppend all_part6 (allAppend all_part7 all_part8)) (allAppend (allAppend all_part9 all_part10) (allAppend all_part11 all_part12)))) (allAppend (allAppend (allAppend all_part13 (allAppend all_part14 all_part15)) (allAppend all_part16 (allAppend all_part17 all_part18))) (allAppend (allAppend all_part19 (allAppend all_part20 all_part21)) (allAppend (allAppend all_part22 all_part23) (allAppend all_part24 all_part25)))))


/-- No compFive terminal lies on a chart. -/
theorem not_used {B₀ dB : ℕ} (mem : (B₀, dB) ∈ charts) (i u w : ℕ) :
    ¬ Row314CompFiveGraph.Used i u (B₀ + dB * w) := by
  intro h
  obtain ⟨j, n, e, u', hit, mem', prior, eq⟩ := terminal_primitive h
  exact all_book j n hit e mem' prior _ mem u' w eq.symm

/-- A chart value is never `Discounted`, for any tariff data. -/
theorem not_discounted_general {B₀ dB : ℕ} (mem : (B₀, dB) ∈ charts)
    (s : ℕ) (fee : ℕ → ℕ) (F Keep Extra : ℕ → Prop) (w : ℕ) :
    ¬ Row314CostedPointed.Discounted s fee F Keep Extra (B₀ + dB * w) := by
  rintro ⟨_, h, _, _, _, ⟨z, _, used, _⟩, _⟩
  exact not_used mem _ _ w used

theorem not_discounted_chart_16 (w : ℕ) : ¬ Discounted (317627589394 + 2484276475105963879170048 * w) :=
  not_discounted_general (by decide) _ _ _ _ _ w

theorem crossed_old_chart_16 (w : ℕ) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((317627589394 + 2484276475105963879170048 * w) - 82) / 288) :=
  Row314InitialArmTransfer.crossed_old_chart_16 w (not_discounted_chart_16 w)

theorem pay_rank_chart_16 (w : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (317627589394 + 2484276475105963879170048 * w)) : Q P (317627589394 + 2484276475105963879170048 * w) :=
  Row314InitialArmTransfer.pay_rank_chart_16 w (not_discounted_chart_16 w) inv below

#print axioms pay_rank_chart_16

theorem not_discounted_chart_1985 (w : ℕ) : ¬ Discounted (23382741615058 + 1617367496813778567168 * w) :=
  not_discounted_general (by decide) _ _ _ _ _ w

theorem crossed_old_chart_1985 (w : ℕ) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((23382741615058 + 1617367496813778567168 * w) - 82) / 288) :=
  Row314InitialArmTransfer.crossed_old_chart_1985 w (not_discounted_chart_1985 w)

theorem pay_rank_chart_1985 (w : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (23382741615058 + 1617367496813778567168 * w)) : Q P (23382741615058 + 1617367496813778567168 * w) :=
  Row314InitialArmTransfer.pay_rank_chart_1985 w (not_discounted_chart_1985 w) inv below

#print axioms pay_rank_chart_1985

theorem not_discounted_chart_2497 (w : ℕ) : ¬ Discounted (29407905059986 + 12635683568857645056 * w) :=
  not_discounted_general (by decide) _ _ _ _ _ w

theorem crossed_old_chart_2497 (w : ℕ) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((29407905059986 + 12635683568857645056 * w) - 82) / 288) :=
  Row314InitialArmTransfer.crossed_old_chart_2497 w (not_discounted_chart_2497 w)

theorem pay_rank_chart_2497 (w : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (29407905059986 + 12635683568857645056 * w)) : Q P (29407905059986 + 12635683568857645056 * w) :=
  Row314InitialArmTransfer.pay_rank_chart_2497 w (not_discounted_chart_2497 w) inv below

#print axioms pay_rank_chart_2497

theorem not_discounted_chart_2653 (w : ℕ) : ¬ Discounted (35149159178002 + 15629716134964267083387673509888 * w) :=
  not_discounted_general (by decide) _ _ _ _ _ w

theorem crossed_old_chart_2653 (w : ℕ) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((35149159178002 + 15629716134964267083387673509888 * w) - 82) / 288) :=
  Row314InitialArmTransfer.crossed_old_chart_2653 w (not_discounted_chart_2653 w)

theorem pay_rank_chart_2653 (w : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (35149159178002 + 15629716134964267083387673509888 * w)) : Q P (35149159178002 + 15629716134964267083387673509888 * w) :=
  Row314InitialArmTransfer.pay_rank_chart_2653 w (not_discounted_chart_2653 w) inv below

#print axioms pay_rank_chart_2653

theorem not_discounted_chart_3009 (w : ℕ) : ¬ Discounted (35433068504914 + 25877879949020457074688 * w) :=
  not_discounted_general (by decide) _ _ _ _ _ w

theorem crossed_old_chart_3009 (w : ℕ) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((35433068504914 + 25877879949020457074688 * w) - 82) / 288) :=
  Row314InitialArmTransfer.crossed_old_chart_3009 w (not_discounted_chart_3009 w)

theorem pay_rank_chart_3009 (w : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (35433068504914 + 25877879949020457074688 * w)) : Q P (35433068504914 + 25877879949020457074688 * w) :=
  Row314InitialArmTransfer.pay_rank_chart_3009 w (not_discounted_chart_3009 w) inv below

#print axioms pay_rank_chart_3009

theorem not_discounted_chart_4033 (w : ℕ) : ¬ Discounted (47483395394770 + 13249474533898474022240256 * w) :=
  not_discounted_general (by decide) _ _ _ _ _ w

theorem crossed_old_chart_4033 (w : ℕ) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((47483395394770 + 13249474533898474022240256 * w) - 82) / 288) :=
  Row314InitialArmTransfer.crossed_old_chart_4033 w (not_discounted_chart_4033 w)

theorem pay_rank_chart_4033 (w : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (47483395394770 + 13249474533898474022240256 * w)) : Q P (47483395394770 + 13249474533898474022240256 * w) :=
  Row314InitialArmTransfer.pay_rank_chart_4033 w (not_discounted_chart_4033 w) inv below

#print axioms pay_rank_chart_4033

theorem not_discounted_chart_4891 (w : ℕ) : ¬ Discounted (81984381279634 + 316501751733026408438600388575232 * w) :=
  not_discounted_general (by decide) _ _ _ _ _ w

theorem crossed_old_chart_4891 (w : ℕ) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((81984381279634 + 316501751733026408438600388575232 * w) - 82) / 288) :=
  Row314InitialArmTransfer.crossed_old_chart_4891 w (not_discounted_chart_4891 w)

theorem pay_rank_chart_4891 (w : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (81984381279634 + 316501751733026408438600388575232 * w)) : Q P (81984381279634 + 316501751733026408438600388575232 * w) :=
  Row314InitialArmTransfer.pay_rank_chart_4891 w (not_discounted_chart_4891 w) inv below

#print axioms pay_rank_chart_4891

end CollatzConjecture.Row314InitialArmDiscounted
